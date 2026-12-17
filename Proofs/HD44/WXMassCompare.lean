import HD44.WXMassBase
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Wild45 (W₁ W₂)
open TrialPoly
open Uniform.Cubic (On extendI len signDir selectSigns select_abs prefactor)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L K H B A κ T J q t η a D δ b ρ g R c₀ h : ℝ}
variable {F : Mat p} {ν : ProbabilityMeasure ℝ} {I : Finset (Fin p)}
variable {W : Weights p B} {s θ z y : Vec p} {u : I → Bool} {x : I → ℝ}


namespace Symbol

theorem frequency_compare {j : (I → ℝ) → ℂ} {V : ℝ} (hv : ν = W₁ ∨ ν = W₂)
    (ne : I.Nonempty) (hn : 0 ≤ H) (gp : 0 < g) (vn : 0 ≤ V)
    (jm : Measurable j) (bd : ∀ v ∈ innerBall n I H,
      ‖prefactor I θ (extendI I x) 0 v * coreTaylor Y q t s θ ν I v - j v‖ ≤
        V * exp (-g*len I v^2)) :
    |(coreDensity Y q t s θ (extendI I x) ν I 0 H).re -
      ((∫ v in innerBall n I H,j v) / ((2*Real.pi:ℝ):ℂ)^I.card).re| ≤
      V * (√(Real.pi/g))^I.card := by
  obtain ⟨ig,vol⟩ := radial_volume I gp
  have i := ig.const_mul V
  have h := compare_integrals (frequency_int hv ne hn Y q t s θ x) jm i.integrableOn
    ((ae_restrict_iff' (ball_meas ..)).mpr (Eventually.of_forall bd))
  rw [←Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [coreDensity,←sub_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*Real.pi)]
  refine (div_le_self (norm_nonneg _) (one_le_pow₀ (by linarith [Real.two_le_pi]))).trans
    (h.trans ?_)
  refine (setIntegral_le_integral i (Eventually.of_forall fun _ => mul_nonneg vn (exp_nonneg _))).trans ?_
  rw [integral_const_mul,vol]

theorem orthant_compare {j : (I → ℝ) → (I → ℝ) → ℂ}
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (pa : padded η t) (des : Mill.design P M Y) (ne : I.Nonempty)
    (io : I.card ≤ order n p) (hv : ν = W₁ ∨ ν = W₂)
    (hn : 0 ≤ H) (cn : 0 ≤ C) (gp : 0 < g)
    (jm : Measurable (Function.uncurry j))
    (bd : ∀ x ∈ innerBall n I R, ∀ v ∈ innerBall n I H,
      let s := selectSigns I u
      let θ := canonicalTilt Y I s κ x
      ‖prefactor I θ (extendI I x) 0 v * coreTaylor Y q t s θ ν I v - j x v‖ ≤
        C^I.card * colSum Y W I * gaussEnvelope Y I κ u x * exp (-g*len I v^2)) :
    let z := boundAt (trim Y) q t
    let s := selectSigns I u
    |(∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I R,
        (coreDensity Y q t s (canonicalTilt Y I s κ x) (extendI I x) ν I 0 H).re) -
      ∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I R,
        ((∫ v in innerBall n I H, j x v) / ((2*Real.pi:ℝ):ℂ)^I.card).re| ≤
      ((C * √(Real.pi/g))*(gaussCost * thresholdPrice η M T κ))^I.card *
        colSum Y W I * joint (table F q) I := by
  intro z s
  let U := Uniform.Cubic.orthant I z ∩ innerBall n I R
  let D := (C * √(Real.pi/g))^I.card * colSum Y W I
  have vn := colSum_nn Y W I
  have dn : 0 ≤ D := by unfold D; positivity
  have um : MeasurableSet U := (Uniform.Cubic.orthant_meas ..).inter (ball_meas ..)
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small des mn (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨ig,pr⟩ := core_envelope_price mn ep kp ku law fac loc lo rs pa des ne io u
  have fi := space_int mn kp law rg cl io hv ne hn q t R z u
  have m : Measurable (fun x =>
      ((∫ v in innerBall n I H, j x v) / ((2*Real.pi:ℝ):ℂ)^I.card).re) :=
    Complex.measurable_re.comp ((jm.stronglyMeasurable.integral_prod_right'
      (ν:=volume.restrict (innerBall n I H))).measurable.div_const _)
  rw [←Real.norm_eq_abs]
  refine (compare_integrals fi m (ig.const_mul D).integrableOn ?_).trans ?_
  swap
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left ((setIntegral_mono_set ig.integrableOn
      (Eventually.of_forall (fun _ => exp_nonneg _))
      (Eventually.of_forall fun _ h => h.1)).trans pr) dn).trans_eq ?_
    unfold D
    rw [mul_pow (C * √(Real.pi/g))]
    ring
  filter_upwards [ae_restrict_mem um] with x hx
  have gm : 0 ≤ gaussEnvelope Y I κ u x := exp_nonneg _
  have mx : Measurable (j x) := jm.comp (measurable_const.prodMk measurable_id')
  rw [Real.norm_eq_abs]
  refine (frequency_compare hv ne hn gp
    (mul_nonneg (mul_nonneg (pow_nonneg cn I.card) vn) gm) mx (bd x hx.2)).trans_eq ?_
  unfold D
  rw [mul_pow]
  ring

end Symbol

end HD44.Six.Counts.SparseRank.Tiles
