import HD44.XTailDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ComplexConjugate
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open Osc.Retain
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}


theorem inversion_conj (P : RowLaw p) (Y : Faces n p) (z : Vec p) (D : Set (Rows n p))
    (s θ y : Vec p) (I : Finset (Fin p)) (σ : ℝ) (v : I → ℝ) :
    conj (Osc.Retain.inversion P Y z D s θ y I σ v) = Osc.Retain.inversion P Y z D s θ y I σ (-v) := by
  unfold Osc.Retain.inversion
  rw [map_mul,Tiles.conj_prefactor]
  unfold Osc.Retain.transform
  rw [← integral_conj]
  simp only [Uniform.Cubic.inside,Tiles.extendI_neg,neg_mul,Finset.sum_neg_distrib,
    Tiles.conj_exp_pair]

theorem lowPart_real (P : RowLaw p) (Y : Faces n p) (z : Vec p) (D : Set (Rows n p))
    (s θ y : Vec p) (I : Finset (Fin p)) (σ c : ℝ) :
    ((lowPart P Y z D s θ y I σ c).re : ℂ) = lowPart P Y z D s θ y I σ c := by
  apply Complex.conj_eq_iff_re.mp
  unfold lowPart
  rw [map_div₀,map_pow,Complex.conj_ofReal,Tiles.symmetric_low_integral n I c _
    (inversion_conj P Y z D s θ y I σ)]

theorem inversion_meas (P : RowLaw p) (my : ∀ j,Measurable (Y j)) (z : Vec p)
    (D : Set (Rows n p)) (s : Vec p) (I : Finset (Fin p)) (κ σ : ℝ) :
    Measurable (fun d : (I → ℝ) × (I → ℝ) =>
      Osc.Retain.inversion P Y z D s (canonicalTilt P I s κ d.1) (extendI I d.1) I σ d.2) := by
  have e (j : Fin p) := Uniform.Cubic.extend_meas I j
  have t (j : Fin p) : Measurable (fun x => canonicalTilt P I s κ x j) :=
    (measurable_pi_apply j).comp (canonicalTilt P I s κ).continuous.measurable
  have pme (j : Fin p) := point_meas my z s j
  have mi : Measurable (fun d : ((I → ℝ) × (I → ℝ)) × Rows n p =>
      Uniform.Cubic.inside I (canonicalTilt P I s κ d.1.1) (point Y z s d.2) d.1.2) := by
    unfold Uniform.Cubic.inside Uniform.Cubic.pair
    fun_prop
  refine Measurable.mul ?_
    (mi.stronglyMeasurable.integral_prod_right' (ν:=(sample P n).restrict D)).measurable
  unfold Uniform.Cubic.prefactor Uniform.Cubic.pair len
  fun_prop

theorem lowDensity_meas (P : RowLaw p) {q a : ℝ} (my : ∀ j,Measurable (polynomials P n q a j))
    (f : Fin p → Osc.Cubic p) (R : ℝ) (I : Finset (Fin p)) (κ J c : ℝ) (u : I → Bool) :
    Measurable (lowDensity P n q a f R I κ J c u) := by
  have h := inversion_meas P my (baseLevel P n q a) (Osc.Retain.region n f R)
    (selectSigns I u) I κ (scaleB n p I.card J q)
  exact Complex.continuous_re.measurable.comp
    ((h.stronglyMeasurable.integral_prod_right'
      (ν:=volume.restrict (Uniform.Cubic.outside n I c)ᶜ)).measurable.div_const _)

end HD44.Six.Counts.SparseRank.Pop
