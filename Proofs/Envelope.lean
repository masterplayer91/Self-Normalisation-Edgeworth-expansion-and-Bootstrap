import Scales
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments Real
open scoped BigOperators

/-- Large-base and rare-rectangle coefficient bound for each retained order.
No cutoff, small-ratio, or characteristic-function condition occurs here. -/
theorem actualCoefficientEnvelope {p} (P:RowLaw p) (A:Fin p→Fin p→ℝ) (B:Set (Vec p)) (s j n:ℕ)
    {q M H x G:ℝ} (q0:0≤q) (lo:(s+1:ℕ)≤q) (hM:0≤M) (hx:1≤x) (H0:0≤H) (G0:0≤G)
    (hn:0<n) (mom:momentBound P q M) (J:mixedGaussianBound A B H x G (3*j)):
    let C:=32*(1+M)
    let E:=∑d∈Finset.range (3*j+1),((d+1:ℕ):ℝ)*2^d*((H*d)^d*((j+1:ℕ):ℝ)*2^d*C^d)
    |((√n)⁻¹)^j*signedCoefficient P A B s j|≤E*G*(((√n)⁻¹)*x^3)^j:=by
  classical
  intro C E
  let h:=(√n)⁻¹
  let w:=h*x^3
  let T:=edgeJet P s j
  let D:=fun z:List (Slot p)=>evalWord (gaussianBoundary A B) z 0
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have nh:(n:ℝ)*h^2=1:=by dsimp [h];rw [inv_pow,sq_sqrt hn'.le,mul_inv_cancel₀ hn'.ne']
  have h0:0≤h:=by dsimp [h];positivity
  have C0:0≤C:=by dsimp [C];positivity
  have w0:0≤w:=by dsimp [w];positivity
  have word (z:List (Slot p)):x^(grade degree z)*|h^j*wordCoefficient T z|≤
      (j+1:ℕ)*2^z.length*C^(grade degree z)*w^j:=by
    have e:=retainedEdgeEquality P s j j le_rfl z (x:=x) nh
    have pos:0≤x^(grade degree z):=pow_nonneg (by linarith) _
    rw [←abs_of_nonneg pos,←abs_mul,show x^(grade degree z)*(h^j*wordCoefficient T z)=
      h^j*x^(grade degree z)*wordCoefficient T z by ring,e]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have bd (k:ℕ) (_:k∈Finset.range (j+1)):
      |if grade degree z=j+2*k then (k.factorial:ℝ)⁻¹*wordPower (scaled n (h*x) (genuine P s)) k z else 0|≤
      2^z.length*C^(grade degree z)*w^j:=by
      by_cases eq:grade degree z=j+2*k
      · rw [if_pos eq];exact omittedGenuineTerm P s k j q0 lo hM mom h0 hx nh z eq
      · rw [if_neg eq,abs_zero];positivity
    apply (Finset.sum_le_sum bd).trans_eq
    simp [mul_assoc]
  have atDegree (d:ℕ) (dm:d≤3*j):
      |boxAt d (fun z=>h^j*wordCoefficient T z*D z)|≤
       (((d+1:ℕ):ℝ)*2^d*((H*d)^d*((j+1:ℕ):ℝ)*2^d*C^d))*G*w^j:=by
    let V:=(H*d)^d*G*((j+1:ℕ)*2^d*C^d*w^j)
    have V0:0≤V:=by dsimp [V];positivity
    apply (patternBudget d _ V V0 ?_).trans_eq (by dsimp [V];ring)
    intro r rd pat pe
    let z:=fun lab:Fin r→Fin p=>List.ofFn (make pat lab)
    have dg (lab):grade degree (z lab)=d:=(makeDegree pat lab).trans pe
    have ln (lab):(z lab).length=r:=List.length_ofFn
    have er (lab):x^d*|h^j*wordCoefficient T (z lab)|≤(j+1:ℕ)*2^d*C^d*w^j:=by
      have b:=word (z lab);rw [dg,ln] at b;apply b.trans;gcongr <;> norm_num
    have der:∑lab,|D (z lab)|≤(H*d)^d*G*x^d:=by simpa [D,z,pe] using J r pat (pe.trans_le dm)
    have xp:0<x^d:=pow_pos (by linarith) _
    have we (lab):|h^j*wordCoefficient T (z lab)|≤((j+1:ℕ)*2^d*C^d*w^j)/x^d:=
      (le_div_iff₀ xp).mpr (by rw [mul_comm];exact er lab)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp_rw [abs_mul _ (D _)]
    apply (Finset.sum_le_sum (fun lab _=>mul_le_mul_of_nonneg_right (we lab) (abs_nonneg (D (z lab))))).trans
    rw [←Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left der (by positivity)).trans_eq
    dsimp only [V];field_simp;ring
  rw [←actualEdgeAction P A B s j (3*j) le_rfl,←boxActionSmul]
  simp_rw [←mul_assoc]
  unfold boxAction
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have ce:=Finset.sum_le_sum (s:=Finset.range (3*j+1)) (fun d hd=>atDegree d (by have a:=Finset.mem_range.mp hd;omega))
  apply ce.trans_eq
  dsimp only [E]
  rw [Finset.sum_mul,Finset.sum_mul]

end SelfNormalized.RowCoefficient
