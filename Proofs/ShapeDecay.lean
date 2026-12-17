import UniformShape
import Mathlib.Analysis.Calculus.ContDiff.Bounds
open MeasureTheory Real Set Finset
open scoped NNReal ContDiff Topology
noncomputable section
namespace SelfNormalized.ShapeInverse
variable {E S:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup S] [NormedSpace ℝ S]

def decay (m:ℕ)(v:E):ℝ:=((1+‖v‖)^m)⁻¹
theorem decay_pos (m:ℕ)(v:E):0<decay m v:=by unfold decay;positivity

/-- A bounded spatial displacement preserves the integrable density envelope. -/
theorem decay_displace {m:ℕ}(v z:E)(B:ℝ)(B0:0≤B)(disp:‖z-v‖≤B):
    decay m v≤(1+B)^m*decay m z:=by
  have ne:‖z‖≤‖z-v‖+‖v‖:=by simpa using norm_add_le (z-v) v
  have pt:1+‖z‖≤(1+B)*(1+‖v‖):=by nlinarith [mul_nonneg B0 (norm_nonneg v)]
  have p:=pow_le_pow_left₀ (by positivity) pt m
  rw [mul_pow] at p
  dsimp only [decay]
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity : 0<(1+‖z‖)^m),←div_eq_inv_mul,div_le_iff₀ (by positivity : 0<(1+‖v‖)^m)]
  exact p

/-- The actual pullback integrand g(Φ(s))J(s), with weighted derivatives of
g and ordinary derivatives of the chart, satisfies the same weighted
spatial bound at each shift. The integral uses this lemma at each physical
space point for its corresponding chart. -/
theorem pullback_decay {r j m:ℕ}(jr:j≤r)(g:E→ℝ)(Φ:S→E)(J:S→ℝ)
    (gd:ContDiff ℝ r g)(fd:ContDiff ℝ r Φ)(jd:ContDiff ℝ r J)
    (s:S)(v:E)(B C D N:ℝ)(Bp:0≤B)(Cp:0≤C)(Dp:0≤D)(Np:0≤N)
    (dis:‖v-Φ s‖≤B)
    (gb:∀i:ℕ,i≤r → ‖iteratedFDeriv ℝ i g (Φ s)‖≤C*decay m (Φ s))
    (fb:∀ i : ℕ, 1 ≤ i → i ≤ r → ‖iteratedFDeriv ℝ i Φ s‖≤D^i)
    (jb:∀i:ℕ,i≤r → ‖iteratedFDeriv ℝ i J s‖≤N):
    ‖iteratedFDeriv ℝ j (fun t=>J t*g (Φ t)) s‖≤
      (∑i∈range (j+1),(j.choose i:ℝ)*N*((j-i).factorial:ℝ)*(C*D^(j-i)*(1+B)^m))*decay m v:=by
  let d:=decay m v
  have dec:=decay_displace (m:=m) (Φ s) v B Bp dis
  have seg(i:ℕ)(ii:i≤j):‖iteratedFDeriv ℝ i (g∘Φ) s‖≤(i.factorial:ℝ)*(C*D^i*(1+B)^m)*d:=by
    have cmp:=norm_iteratedFDeriv_comp_le gd fd (by exact_mod_cast ii.trans jr : (i:WithTop ℕ∞)≤r) s
      (fun a h=>gb a ((h.trans ii).trans jr)) (fun a h b=>fb a h ((b.trans ii).trans jr))
    apply cmp.trans
    have pos:0≤(i.factorial:ℝ)*C*D^i:=by positivity
    convert mul_le_mul_of_nonneg_left dec pos using 1 <;> dsimp only [d] <;>ring
  have mulb:=norm_iteratedFDeriv_mul_le jd (gd.comp fd) s (by exact_mod_cast jr : (j:WithTop ℕ∞)≤r)
  apply mulb.trans
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  have ij:=Nat.lt_succ_iff.mp (mem_range.mp hi)
  have lhs:=mul_le_mul (mul_le_mul_of_nonneg_left (jb i (ij.trans jr)) (by positivity : 0≤(j.choose i:ℝ)))
      (seg (j-i) (Nat.sub_le ..)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) Np)
  apply lhs.trans_eq
  dsimp only [d];ring
end SelfNormalized.ShapeInverse
