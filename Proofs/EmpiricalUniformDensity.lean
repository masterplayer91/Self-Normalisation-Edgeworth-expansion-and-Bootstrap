import EmpiricalPolynomialEnvelope
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace BigOperators FourierTransform
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
open SelfNormalized.FittedDensity
def bandWeight (p r:ℕ)(x:EV p):ℝ:=(1+‖x‖)^(-(p+r+1:ℝ))

theorem integrable_band_weight (p r a:ℕ)(ar:a≤r):
    Integrable (fun x:EV p=>‖x‖^a*bandWeight p r x):=by
  have i0:Integrable (fun x:EV p=>(1+‖x‖)^(-(p+1:ℝ))):=by
    apply integrable_one_add_norm
    simp [EV]
  have m0:Measurable fun x:EV p=>‖x‖^a*bandWeight p r x:=by dsimp [bandWeight];fun_prop
  apply i0.mono' m0.aestronglyMeasurable;filter_upwards with x
  let t:=1+‖x‖
  have t1:1≤t:=by dsimp [t];linarith [norm_nonneg x]
  have tp:0<t:=lt_of_lt_of_le zero_lt_one t1
  have A:‖x‖^a≤t^(r:ℝ):=by
    rw [rpow_natCast];exact (pow_le_pow_left₀ (norm_nonneg x) (by dsimp[t];linarith:‖x‖≤t) a).trans (pow_le_pow_right₀ t1 ar)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤‖x‖^a*bandWeight p r x from mul_nonneg (by positivity) (rpow_nonneg tp.le _))]
  change ‖x‖^a*t^(-(p+r+1:ℝ))≤t^(-(p+1:ℝ))
  apply (mul_le_mul_of_nonneg_right A (rpow_nonneg tp.le _)).trans_eq
  rw [←rpow_add tp];congr 1;ring

/-- A common integrable envelope of every prescribed polynomial degree for the
actual Gaussian-noised bounded regular component blocks, uniform in n. -/
theorem uniform_group_weight (p r:ℕ){b ρ α τ:ℝ}(bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ):
    ∃C:ℝ,0<C ∧ ∀(n m:ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(α*(n:ℝ)≤(m:ℝ))→2*b≤(n:ℝ)^5→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^5→‖charFun μ w‖≤ρ)→
      ∀v:EV p,‖charFun (noised (groupLaw μ m h) (τ/(n:ℝ)^4)) v‖≤C*bandWeight p r v:=by
  let c:=(1-ρ^2)/(8*b^2)
  have cp:0<c:=by dsimp [c];apply div_pos _ (by positivity);nlinarith only [mul_pos (sub_pos.mpr rr) (by linarith:0<1+ρ)]
  obtain ⟨C,Cp,bd⟩:=scalar_uniform_envelope (p+r+1) cp bp ap zp
  refine ⟨C,Cp,?_⟩
  intro n m μ inst h hp hs mass D gap v
  have np:n≠0:=by intro h0;subst n;norm_num at hs
  have n1:1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr np
  have mpos:0<m:=by exact_mod_cast (mul_pos ap (lt_of_lt_of_le zero_lt_one n1)).trans_le mass
  have first:=noised_group_envelope μ mpos hp bp D rp rr gap (τ/(n:ℝ)^4) v
  have env:=bd (n:ℝ) (m:ℝ) h ‖v‖ n1 mass hp hs (norm_nonneg _)
  have hlt:0<1+‖v‖:=by positivity
  have bwt:bandWeight p r v=((1+‖v‖)^(p+r+1))⁻¹:=by
    dsimp only [bandWeight];rw [rpow_neg hlt.le,←rpow_natCast];push_cast;rfl
  rw [bwt,←div_eq_mul_inv,le_div_iff₀ (pow_pos hlt _),mul_comm]
  exact (mul_le_mul_of_nonneg_left first (pow_pos hlt _).le).trans env

/-- The distribution and the common integrable Fourier majorant are concrete.
Only the ordinary moments of the actual noised group laws are exposed. -/
theorem labelled_density_weight (p r K G:ℕ)(g:K<G){b ρ α τ:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ):
    ∃D:ℝ, ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→2*b≤(n:ℝ)^5→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^5→‖charFun μ w‖≤ρ)→
      ∀B:ℝ,0≤B→
      let ν:=fun i=>noised (groupLaw μ (m i) h) (τ/(n:ℝ)^4)
      (∀i a,a≤K→Integrable (fun x:EV p=>‖x‖^a) (ν i))→
      (∀i a,a≤K→(∫x:EV p,‖x‖^a ∂ν i)≤B)→
      ∀w:EV p, ‖w‖^K*‖iteratedFDeriv ℝ r (𝓕 (fun t=>∏i,charFun (ν i) t)) w‖≤
      (2*Real.pi)^r*(2*r+2:ℝ)^K*
       ∑j ∈ range (r+1) ×ˢ range (K+1),groupCost G j.2 B*D:=
  by
    obtain ⟨C,Cp,ev⟩:=uniform_group_weight p r bp rp rr ap zp
    let W(x:EV p):=C*bandWeight p r x
    let I(a:ℕ):=∫x:EV p,‖x‖^a*W x
    let D:=∑a ∈ range (r+1),I a
    have ii(a:ℕ)(ar:a≤r):Integrable (fun x:EV p=>‖x‖^a*W x):=by
      simpa only [W,mul_left_comm] using (integrable_band_weight p r a ar).const_mul C
    have Is(a):0≤I a:=integral_nonneg (fun x=>mul_nonneg (by positivity) (mul_nonneg Cp.le (rpow_nonneg (by positivity) _)))
    refine ⟨D,?_⟩
    intro n m μ inst h hp hs mass Dband gap B B0 ν mom M w
    have H:=actual_blocks_density_shift (V:=EV p) g ν B B0 mom M W (fun i v=>ev n (m i) μ hp hs (mass i) Dband gap v) ii w
    apply H.trans;apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum;intro j mem
    apply mul_le_mul_of_nonneg_left
     (Finset.single_le_sum (f:=I) (fun a _=>Is a) (Finset.mem_product.mp mem).1)
    unfold groupCost;positivity
end SelfNormalized.EmpiricalOrdinary
