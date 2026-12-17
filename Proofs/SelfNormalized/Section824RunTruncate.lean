import SelfNormalized.Section824RunGram
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

open SelfNormalized.EmpiricalGram
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {ρ b B : ℝ}

/-- A full coefficient-space gap, using all nonconstant features of
the polynomial lift. -/
def featureGap (μ : Measure Ω) (Y : Fin d → Ω → ℝ) (b ρ : ℝ) : Prop :=
  ∀ t : Fin d → ℝ, b^2 ≤ ∑ i, t i ^ 2 →
    ‖phi μ (fun x => ∑ i, t i * Y i x)‖ ≤ ρ

/-- The same deletion event is used for every feature. -/
def clipFeature (S : Set Ω) (B : ℝ) (Y : Fin d → Ω → ℝ) (i : Fin d) :=
  S.indicator (fun x => Y i x/B)

theorem clip_measurable (S : Set Ω) (sm : MeasurableSet S) (B : ℝ)
    (Y : Fin d → Ω → ℝ) (ym : ∀ i, Measurable (Y i)) (i : Fin d) :
    Measurable (clipFeature S B Y i) := ((ym i).div_const B).indicator sm

omit [MeasurableSpace Ω] in
theorem clip_le_one (S : Set Ω) (bp : 0 < B) (Y : Fin d → Ω → ℝ)
    (yb : ∀ x ∈ S, ∀ i, |Y i x| ≤ B) (i : Fin d) (x : Ω) :
    |clipFeature S B Y i x| ≤ 1 := by
  by_cases h : x ∈ S
  · rw [clipFeature,indicator_of_mem h, abs_div,abs_of_pos bp]
    exact (div_le_one bp).mpr (yb x h i)
  · rw [clipFeature, indicator_of_not_mem h,abs_zero]
    exact zero_le_one

/-- A quantitative Gram lower bound for the bounded component, with
explicit dependence only on the gap, frequency scale and cutoff. -/
theorem clip_gram (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Fin d → Ω → ℝ)
    (ym : ∀ i, Measurable (Y i)) (gap : featureGap μ Y b ρ) (bp : 0 < b)
    (S : Set Ω) (sm : MeasurableSet S) (small : μ.real Sᶜ ≤ (1-ρ)/4)
    (Bp : 0 < B) (yb : ∀ x ∈ S, ∀ i, |Y i x| ≤ B) (z : Fin d → ℝ) :
    (1-ρ)/(b*B)^2 * (∑ i,z i^2) ≤ form (gram μ (clipFeature S B Y)) z := by
  let U := ∑ i,z i^2
  let g := fun x => ∑ i, z i * clipFeature S B Y i x
  have ⟨ig,ge⟩ := bounded_gram_form μ _ (clip_measurable S sm B Y ym)
    (clip_le_one S Bp Y yb) z
  rw [← ge]
  change (1-ρ)/(b*B)^2 * U ≤ ∫ x,g x^2 ∂μ
  have un : 0 ≤ U := by unfold U; positivity
  rcases un.eq_or_lt with flat | up
  · rw [←flat,mul_zero]
    exact integral_nonneg fun _ => sq_nonneg _
  let a := b/√U
  have ap : 0 < a := by unfold a; positivity
  have eq : a^2*U = b^2 := by
    unfold a
    rw [div_pow, Real.sq_sqrt up.le, div_mul_cancel₀ _ up.ne']
  let t := fun i => a*z i
  have big : b^2 ≤ ∑ i, t i ^ 2 := by
    simp only [t,mul_pow, ← Finset.mul_sum]
    exact eq.ge
  let f := fun x => ∑ i,t i * Y i x
  have fm : Measurable f := Finset.measurable_sum _ fun i _ => measurable_const.mul (ym i)
  have reg (x : Ω) (hx : x ∈ S) : f x = (a*B) * g x := by
    unfold f g
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [clipFeature,indicator_of_mem hx]
    unfold t
    field_simp
    ring
  have en := energy_of_gap μ f g fm ig S sm small (a*B) reg (gap t big)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right en up.le).trans_eq ?_
  rw [mul_pow,mul_pow,← eq]
  ring

/-- A law-dependent threshold works simultaneously for the raw-row
height and every lifted coordinate. -/
theorem bounded_features (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Fin d → Ω → ℝ)
    (ym : ∀ i, Measurable (Y i)) (height : Ω → ℝ) (hm : Measurable height)
    (ru : ρ < 1) :
    ∃ (B : ℝ) (S : Set Ω), 0 < B ∧ MeasurableSet S ∧ μ.real Sᶜ ≤ (1-ρ)/4 ∧
      (∀ x ∈ S, |height x| ≤ B) ∧ (∀ x ∈ S, ∀ i, |Y i x| ≤ B) := by
  let R := fun x => |height x| + ∑ i, |Y i x|
  have rm : Measurable R := hm.abs.add (Finset.measurable_sum _ (fun i _ => (ym i).abs))
  obtain ⟨B,Bp,prob⟩ := bounded_mass μ R rm (by linarith : 0 < (1-ρ)/4)
  let S := {x | R x ≤ B}
  refine ⟨B,S,Bp,measurableSet_le rm measurable_const,?_,?_,?_⟩
  · refine le_trans (measureReal_mono ?_) prob
    intro x h
    change ¬R x ≤ B at h
    exact lt_of_not_ge h
  · exact fun x hx => (le_add_of_nonneg_right (by positivity : 0 ≤ ∑ i, |Y i x|)).trans hx
  · intro x hx i
    exact (Finset.single_le_sum (s:=Finset.univ) (f:=fun i => |Y i x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left (abs_nonneg (height x))).trans hx)

end SelfNormalized.TwoRunBounds
end
