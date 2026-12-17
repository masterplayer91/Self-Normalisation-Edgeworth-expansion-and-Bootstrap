import FourthCenteredAverage
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalMoments
/-- A scalar centered sample average at a fixed threshold. The price is linear
in the envelopes on the squared second and the fourth centered moments. -/
theorem iid_fourth_deviation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) [NeZero n] (g : Ω → ℝ) (mg : Measurable g) {B L₂ L₄ δ : ℝ}
    (bd : ∀ᵐ z ∂μ, |g z| ≤ B) (zero : (∫ z,g z ∂μ)=0)
    (v : (∫ z,g z^2 ∂μ)^2 ≤ L₂) (t : (∫ z,g z^4 ∂μ) ≤ (n:ℝ)*L₄) (dp : 0<δ) :
    (Measure.pi (fun _:Fin n=>μ)).real {x | δ ≤ |ravg g x|} ≤
      (L₄+3*L₂)/(δ^4*(n:ℝ)^2) := by
  let Q:=Measure.pi (fun _:Fin n=>μ)
  let S:=fun x:Fin n→Ω=>∑i,g (x i)
  have ⟨si,e⟩:=iid_fourth_sum μ g mg bd zero n
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  let U:=(n:ℝ)*δ
  have up:0<U:=mul_pos np dp
  have ev:{x:Fin n→Ω|δ≤|ravg g x|}⊆{x|U^4≤S x^4}:=by
    intro x hx
    change δ≤|(n:ℝ)⁻¹ * S x| at hx
    rw [abs_mul,abs_of_pos (inv_pos.mpr np),inv_mul_eq_div] at hx
    have b:=pow_le_pow_left₀ up.le (show U≤|S x| by dsimp [U];linarith [(le_div_iff₀ np).mp hx]) 4
    simpa only [Even.pow_abs (n:=4) (by decide)] using b
  have mk:=mul_meas_ge_le_integral_of_nonneg (μ:=Q) (f:=fun x=>S x^4)
    (ae_of_all _ (fun x=>by positivity)) si (U^4)
  have t₀:=sq_nonneg (∫ z,g z^2 ∂μ)
  have h1:=mul_le_mul_of_nonneg_left t np.le
  have h2:=mul_le_mul_of_nonneg_left v (show 0≤3*(n:ℝ)^2 by positivity)
  have h3:=mul_nonneg (mul_nonneg (by norm_num:0≤(3:ℝ)) np.le) t₀
  rw [e] at mk
  have h4: U^4*Q.real {x|U^4≤S x^4} ≤ (n:ℝ)^2*(L₄+3*L₂):=by nlinarith only [mk,h1,h2,h3]
  apply (measureReal_mono ev).trans
  rw [le_div_iff₀ (by positivity : 0<δ^4*(n:ℝ)^2)]
  apply (mul_le_mul_right (show 0<(n:ℝ)^2 by positivity)).mp
  dsimp only [U] at h4
  nlinarith only [h4]
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.iid_fourth_deviation
