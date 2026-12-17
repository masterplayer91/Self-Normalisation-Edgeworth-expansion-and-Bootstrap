import HD44.VCommon
import HD44.RDensityLocalMatch
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Uniform.Cubic
open Counts.SparseRank (popLinear pop_meas kernelBlock tailKernel)
open Correction (Faces)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {σ r B b : ℝ}
  {P : RowLaw p} {I : Finset (Fin p)} {D : Set (Rows n p)} {Y : Faces n p}
  {a t s : Vec p}

/-- A translated product density on the selected coordinates. -/
def spatialProd (Y : Faces n p) (a s : Vec p) (I : Finset (Fin p)) (σ : ℝ)
    (X : Rows n p) (x : I → ℝ) :=
  ∏ j : I,normalDensity σ (point Y a s X j - x j)

theorem spatialProd_nn (sp : 0 < σ) (X : Rows n p) (x : I → ℝ) :
    0 ≤ spatialProd Y a s I σ X x := by
  have d := GaussianPair.dens0_pos
  apply prod_nonneg
  intro j _
  unfold normalDensity
  positivity

theorem spatialProd_mass (Y : Faces n p) (a s : Vec p) (I : Finset (Fin p))
    (sp : 0 < σ) (X : Rows n p) :
    (∫ x, spatialProd Y a s I σ X x) = 1 := by
  have h := integral_fintype_prod_eq_prod (E:=fun _ => ℝ) I
    (fun j => fun x => normalDensity σ (point Y a s X j-x))
  exact h.trans (by simp only [whole_normal sp,Finset.prod_const_one])

theorem spatialProd_joint (P : RowLaw p) (my : ∀ j,Measurable (Y j))
    (a s : Vec p) (I : Finset (Fin p)) (sp : 0 < σ) :
    Integrable (Function.uncurry (spatialProd Y a s I σ)) ((sample P n).prod volume) := by
  have mp (j : Fin p) : Measurable (fun X => point Y a s X j) :=
    (measurable_const.mul (pop_meas j)).sub ((my j).sub measurable_const)
  have mf : Measurable (Function.uncurry (spatialProd Y a s I σ)) := by
    apply Finset.measurable_prod
    intro j _
    have e : Measurable (fun z : Rows n p × (I → ℝ) => point Y a s z.1 j-z.2 j) :=
      ((mp j).comp measurable_fst).sub ((measurable_pi_apply j).comp measurable_snd)
    exact measurable_const.mul (((e.pow_const 2).neg.div_const _).exp)
  rw [integrable_prod_iff mf.aestronglyMeasurable]
  constructor
  · filter_upwards with X
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (spatialProd_mass Y a s I sp X))
  · refine Integrable.mono' (integrable_const (1:ℝ))
      (mf.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    filter_upwards with X
    change ‖∫ x, ‖spatialProd Y a s I σ X x‖‖ ≤ (1:ℝ)
    simp_rw [Real.norm_of_nonneg (spatialProd_nn sp _ _),spatialProd_mass Y a s I sp X]
    simp

theorem spatialProd_restrict (P : RowLaw p) (my : ∀ j,Measurable (Y j))
    (a s : Vec p) (D : Set (Rows n p)) (I : Finset (Fin p)) (sp : 0 < σ)
    (O : Set (I → ℝ)) :
    Integrable (Function.uncurry (spatialProd Y a s I σ))
      (((sample P n).restrict D).prod (volume.restrict O)) := by
  rw [Measure.prod_restrict]
  exact (spatialProd_joint P my a s I sp).integrableOn

theorem signed_eq_spatial (P : RowLaw p) (Y : Faces n p) (a : Vec p)
    (D : Set (Rows n p)) (I : Finset (Fin p)) (σ : ℝ) (u : I → Bool) :
    signedDensity P Y a D I σ u =
      fun x => ∫ X in D,spatialProd Y a (selectSigns I u) I σ X x ∂sample P n := by
  funext x
  unfold signedDensity density spatialProd
  apply integral_congr_ae
  filter_upwards with X
  apply prod_congr rfl
  intro j _
  simp [extendI,j.property]

theorem signed_integrable (P : RowLaw p) (my : ∀ j,Measurable (Y j)) (a : Vec p)
    (D : Set (Rows n p)) (I : Finset (Fin p)) (sp : 0 < σ) (u : I → Bool) :
    Integrable (signedDensity P Y a D I σ u) := by
  have h := spatialProd_restrict P my a (selectSigns I u) D I sp Set.univ
  rw [Measure.restrict_univ] at h
  rw [signed_eq_spatial]
  exact h.integral_prod_right

theorem signed_integrableOn (P : RowLaw p) (my : ∀ j,Measurable (Y j)) (a : Vec p)
    (D : Set (Rows n p)) (I : Finset (Fin p)) (sp : 0 < σ) (t : Vec p) (u : I → Bool) :
    IntegrableOn (signedDensity P Y a D I σ u) (orthant I t) :=
  (signed_integrable P my a D I sp u).integrableOn

theorem signed_nonneg (P : RowLaw p) (Y : Faces n p) (a : Vec p) (D : Set (Rows n p))
    (I : Finset (Fin p)) (sp : 0 < σ) (u : I → Bool) (x : I → ℝ) :
    0 ≤ signedDensity P Y a D I σ u x := by
  rw [signed_eq_spatial]
  exact integral_nonneg fun X => spatialProd_nn sp X x

theorem signed_mass (P : RowLaw p) (my : ∀ j,Measurable (Y j)) (a : Vec p)
    (D : Set (Rows n p)) (I : Finset (Fin p)) (sp : 0 < σ) (u : I → Bool) :
    (∫ x,signedDensity P Y a D I σ u x) = (sample P n).real D := by
  have h := spatialProd_restrict P my a (selectSigns I u) D I sp Set.univ
  rw [Measure.restrict_univ] at h
  rw [signed_eq_spatial,←integral_integral_swap h]
  simp only [spatialProd_mass _ _ _ _ sp,setIntegral_const,smul_eq_mul,mul_one]

end HD44.Six.Osc.Retain
