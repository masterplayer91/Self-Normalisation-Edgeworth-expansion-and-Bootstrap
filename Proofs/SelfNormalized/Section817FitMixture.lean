import SelfNormalized.Section817FitL1

/-! The two numerator signs use the same fitted observations and weight law.
The auxiliary sum of measures only represents the two terms of the average. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

def fitSignLaw (ν : ProbabilityMeasure ℝ) (n : ℕ) (s : ℝ) : Measure (ℝ × Vec n) :=
  (sample ν n).map (fun w => (s,w))

def fitPair (ν : ProbabilityMeasure ℝ) (n : ℕ) : Measure (ℝ × Vec n) :=
  fitSignLaw ν n 1 + fitSignLaw ν n (-1)

instance fitSignLaw_finite (ν : ProbabilityMeasure ℝ) (n : ℕ) (s : ℝ) :
    IsFiniteMeasure (fitSignLaw ν n s) := by unfold fitSignLaw; infer_instance
instance fitPair_finite (ν : ProbabilityMeasure ℝ) (n : ℕ) :
    IsFiniteMeasure (fitPair ν n) := by unfold fitPair; infer_instance

theorem fit_sign_integrable (wgt : weightClass ν B) {E : Type} [NormedAddCommGroup E]
    {f : ℝ × Vec n → E} (fc : Continuous f) (s : ℝ) : Integrable f (fitSignLaw ν n s) := by
  let S := Set.pi (Set.univ : Set (Fin n)) (fun _ => Set.Icc (-B) B)
  have h : IsCompact S := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn
    (show Continuous (fun w : Vec n => f (s,w)) from fc.comp (continuous_const.prodMk continuous_id)).continuousOn
  rw [fitSignLaw,integrable_map_measure fc.aestronglyMeasurable (by fun_prop : Measurable
    (fun w : Vec n => (s,w))).aemeasurable]
  refine (integrable_const C).mono' (fc.comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
  have cap : ∀ᵐ w ∂sample ν n, ∀ j, |w j| ≤ B := by
    apply ae_all_iff.mpr
    intro j
    exact (sample_row_preserving ν j).quasiMeasurePreserving.ae wgt.2.2
  filter_upwards [cap] with w hw
  exact hC w (fun j _ => abs_le.mp (hw j))

theorem fit_pair_integrable (wgt : weightClass ν B) {E : Type} [NormedAddCommGroup E]
    {f : ℝ × Vec n → E} (fc : Continuous f) : Integrable f (fitPair ν n) :=
  (fit_sign_integrable wgt fc 1).add_measure (fit_sign_integrable wgt fc (-1))

def fitTrial (J : Fin k → Fin p) (x : Rows n p) (t : ℝ) (u : ℝ × Vec n) : Vec k :=
  fun j => t/2 + (u.1*(∑ i,resample x u.2 i (J j))/√n -
      t/2*coordinateEmpiricalSquare (J j) (resample x u.2))

theorem fit_trial_cont (J : Fin k → Fin p) (x : Rows n p) (t : ℝ) :
    Continuous (fitTrial J x t) := by
  unfold fitTrial resample coordinateEmpiricalSquare
  fun_prop

theorem fit_trial_phase (J : Fin k → Fin p) (x : Rows n p) (t : ℝ) (s : ℝ)
    (w : Vec n) (a : Fin k → ℂ) :
    (∑ j,a j*(fitTrial J x t (s,w) j : ℂ)) =
      correction a t + signedTangent a t J x w s := by
  unfold fitTrial correction signedTangent
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  push_cast; ring

theorem fit_pair_transform (wgt : weightClass ν B) (J : Fin k → Fin p)
    (x : Rows n p) (t : ℝ) (a : Fin k → ℂ) :
    (∫ u, ((1/2:ℝ):ℂ)*Complex.exp (∑ j,a j*(fitTrial J x t u j : ℂ)) ∂fitPair ν n) =
      tangentCF ν a t J x := by
  let f := fun u => ((1/2:ℝ):ℂ)*Complex.exp (∑ j,a j*(fitTrial J x t u j : ℂ))
  have h := fit_trial_cont J x t
  have fc : Continuous f := by unfold f; fun_prop
  have e (s : ℝ) : (∫u,f u ∂fitSignLaw ν n s) =
      ((1/2:ℝ):ℂ)*(∫w,Complex.exp (correction a t+signedTangent a t J x w s) ∂sample ν n) := by
    rw [fitSignLaw,integral_map (by fun_prop : Measurable (fun w : Vec n => (s,w))).aemeasurable
      fc.aestronglyMeasurable]
    simp only [f,fit_trial_phase,integral_const_mul]
  change (∫u,f u ∂fitPair ν n) = _
  rw [fitPair,integral_add_measure (fit_sign_integrable wgt fc _) (fit_sign_integrable wgt fc _),
    e,e,tangentCF]
  unfold even;push_cast;ring

end OrdinaryWildThreeHalves.EvenFit
end
