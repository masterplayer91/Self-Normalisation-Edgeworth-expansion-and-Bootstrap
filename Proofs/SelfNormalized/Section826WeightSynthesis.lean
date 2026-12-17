import SelfNormalized.Section826WeightFamily
import SelfNormalized.Section826WeightInverse
import SelfNormalized.Section825RunTrial
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

/-- A partial inverse transform in the numerator frequencies, evaluated
at the actual scatter coordinate. -/
def bandTrial (m n : ℕ) (f : RankPlane p → ℂ) (y : RankPlane p) : ℂ :=
  ∫ s : degreeSlots p 1 → ℝ, if ‖s‖ ≤ (n:ℝ)^m then
    f (s,y.2) * Complex.exp (↑(∑ i, s i * y.1 i) * Complex.I) else 0

theorem scatter_synthesis {f : RankPlane p → ℂ}
    (hf : SmoothBand m k n H f) (hi : Integrable (scatterWeight m n f) volume)
    (y : RankPlane p) :
    synthesis volume (scatterWeight m n f) y = bandTrial m n f y := by
  let g := scatterWeight m n f
  have h : Integrable g (volume.prod volume) := hi
  have ig : Integrable (fun z => g z * Complex.exp (↑(planePair z y) * Complex.I))
      (volume.prod volume) := by
    have gm : Measurable g := measurable_scatterWeight hf.1 m n
    refine h.norm.mono' (Measurable.aestronglyMeasurable ?_) ?_
    · unfold planePair
      fun_prop
    filter_upwards with z
    simp [norm_mul, Complex.norm_exp_ofReal_mul_I]
  refine (integral_prod _ ig).trans ?_
  unfold bandTrial
  apply integral_congr_ae
  filter_upwards [h.prod_right_ae] with s hs
  by_cases small : ‖s‖ ≤ (n:ℝ)^m
  · let u := fun x => f (s,x)
    obtain ⟨hc,hj,_,_⟩ := hf.2 s small
    have iu : Integrable u volume := by
      refine (hj 0 (Nat.zero_le _)).norm.mono' hc.continuous.aestronglyMeasurable ?_
      filter_upwards with x
      exact le_of_eq (norm_iteratedFDeriv_zero.symm)
    have unit : IsUnit (scatterFactor p : ℂ) := by
      rw [isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
      unfold scatterFactor
      positivity
    simp only [g, scatterWeight, if_pos small] at hs ⊢
    have it : Integrable (scatterTransform u) volume :=
      (integrable_const_mul_iff unit _).mp hs
    have inv := scatterTransform_inverse hc.continuous iu it y.2
    let c := Complex.exp (↑(∑ i, s i * y.1 i) * Complex.I)
    refine Eq.trans ?_ (congrArg (fun z => z * c) inv)
    dsimp only
    rw [← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    unfold planePair scatterFactor c
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    dsimp only
    ac_rfl
  simp [g, scatterWeight, small]

theorem smoothBand_synthesis [NeZero n] {f : RankPlane p → ℂ}
    (hn : 0 ≤ H) (hf : SmoothBand m k n H f) (y : RankPlane p) :
    synthesis volume (scatterWeight m n f) y = bandTrial m n f y := by
  obtain ⟨_,_,wt⟩ := spectral_of_smoothBand p zero_lt_one hn m k
  exact scatter_synthesis hf (weight_int (wt n f hf)) y

open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound)

/-- The actual observable test can be given directly by a smooth scatter
profile and a finite numerator integral. The approximation is simultaneous
over all such profiles and both resampling laws. -/
theorem observable_smoothBand [NeZero p] {b ρ M : ℝ} (P : RowLaw p)
    (gap : liftGap P 4 b ρ) (bp : 0 < b) (ru : ρ < 1) (mom : momentBound P 3 M)
    (hn : 0 ≤ H) (m k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ [NeZero n],
      let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
      ∃ L : Rows n p → ℝ, Measurable L ∧ Integrable L Q ∧
        (∫ x, L x ∂Q) ≤ C/(n:ℝ)^2 ∧
        ∀ (x : Rows n p) (ν : ProbabilityMeasure ℝ), ν=runOneLaw ∨ ν=runTwoLaw →
          ∀ f : RankPlane p → ℂ, SmoothBand m k n H f →
          ‖(∫ w, bandTrial m n f (observedPlane x w) ∂runWeights ν n) -
            (∫ z, scatterWeight m n f z * runApprox ν x z)‖ ≤ L x := by
  obtain ⟨a,ap,e⟩ := observable_mean P gap bp ru mom
  obtain ⟨U,up,wt⟩ := spectral_of_smoothBand p ap hn m k
  obtain ⟨C,cp,t⟩ := e U up (m * firstOrder p k)
  refine ⟨C,cp,?_⟩
  intro n inst Q
  obtain ⟨L,lm,li,lb,err⟩ := t n
  refine ⟨L,lm,li,lb,?_⟩
  intro x ν law f hf
  have h := err x ν law volume _ (wt n f hf)
  simp_rw [smoothBand_synthesis hn hf] at h
  exact h

#print axioms smoothBand_synthesis
#print axioms observable_smoothBand

end SelfNormalized.TwoRunBounds
end
