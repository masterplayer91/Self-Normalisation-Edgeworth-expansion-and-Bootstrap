import SelfNormalized.Section828Ref
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
variable {g h:RankPlane p→ℂ}

variable {X:Type*} [MeasurableSpace X] {Q:Measure X} [IsProbabilityMeasure Q]
    {f j₁ j₂ q₁ q₂:X→ℝ} {S:Set X} {A J N D W:ℝ} [NeZero n]

/-- The pointwise comparisons with the reference give an absolute cost,
whereas the oscillatory comparison uses the signed expectation. -/
theorem slope_combine (bn:0≤B) (jn:0≤J) (nn:0≤N) (dn:0≤D)
    (fi:Integrable f Q) (fb:∀x,|f x|≤B) (fm:(∫x,|f x| ∂Q)≤A/n)
    (rare:Q.real S≤L/(n:ℝ)^2)
    (gs:∀x∉S,|q₁ x-s|≤N/(n:ℝ)^2) (gt:∀x∉S,|q₂ x-t|≤N/(n:ℝ)^2)
    (glip:∀x,|q₁ x-q₂ x|≤J*|s-t|) (gi:Integrable q₁ Q) (gj:Integrable q₂ Q)
    (st:|s-t|≤1/(n:ℝ))
    (fourier:Integrable (fun x=>f x*((j₁ x-j₂ x)-(q₁ x-q₂ x))) Q ∧
      |∫x,f x*((j₁ x-j₂ x)-(q₁ x-q₂ x)) ∂Q|≤D/(n:ℝ)^2*W^2 * |s-t|):
    Integrable (fun x=>f x*((j₁ x-j₂ x)-(s-t))) Q ∧
      |∫x,f x*((j₁ x-j₂ x)-(s-t)) ∂Q|≤(D*W^2+(2*N*A+B*(J+1)*L))/(n:ℝ)^3:=by
  have ref:=ref_mean bn jn nn fi fb fm rare gs gt glip st
  have ji:Integrable (fun x=>(q₁ x-q₂ x)-(s-t)) Q:=
    (gi.sub gj).sub (integrable_const _)
  have ri:Integrable (fun x=>f x*((q₁ x-q₂ x)-(s-t))) Q:=by
    refine (ji.abs.const_mul B).mono' (fi.aestronglyMeasurable.mul ji.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (fb x) (abs_nonneg _)
  have e:(fun x=>f x*((j₁ x-j₂ x)-(s-t)))=fun x=>
      f x*((j₁ x-j₂ x)-(q₁ x-q₂ x))+f x*((q₁ x-q₂ x)-(s-t)):=by funext x;ring
  rw [e,integral_add fourier.1 ri]
  refine ⟨fourier.1.add ri,(abs_add_le ..).trans ?_⟩
  refine (add_le_add (fourier.2.trans (mul_le_mul_of_nonneg_left st (by positivity))) ref).trans_eq ?_
  ring

omit [IsProbabilityMeasure Q] in
theorem slope_scale {C:ℝ}
    (bound:Integrable (fun x=>f x*((j₁ x-j₂ x)-(t+1/(n:ℝ)-t))) Q ∧
      |∫x,f x*((j₁ x-j₂ x)-(t+1/(n:ℝ)-t)) ∂Q|≤C/(n:ℝ)^3):
    Integrable (fun x=>f x*((n:ℝ)*(j₁ x-j₂ x)-1)) Q ∧
      |∫x,f x*((n:ℝ)*(j₁ x-j₂ x)-1) ∂Q|≤C/(n:ℝ)^2:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have e:(fun x=>f x*((n:ℝ)*(j₁ x-j₂ x)-1))=
      fun x=>(n:ℝ)*(f x*((j₁ x-j₂ x)-(t+1/(n:ℝ)-t))):=by
    funext x
    rw [add_sub_cancel_left,mul_left_comm (n:ℝ),mul_sub (n:ℝ) (j₁ x-j₂ x),mul_one_div,div_self np.ne']
  rw [e,integral_const_mul,abs_mul,abs_of_pos np]
  refine ⟨bound.1.const_mul _,(mul_le_mul_of_nonneg_left bound.2 np.le).trans_eq ?_⟩
  field_simp
  ring

#print axioms slope_combine
#print axioms slope_scale
end SelfNormalized.TwoRunBounds.Pop
end
