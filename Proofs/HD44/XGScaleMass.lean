import HD44.XGScale
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

open Uniform.Cubic (orthant orthant_meas)
theorem scaleDensity (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    {r : ℝ} (rp : 0 < r) (c : ℝ) (u : I → Bool) (x : I → ℝ) :
    Tiles.Inversion.density (scaleWave P F I κ c r u) x =
      (r ^ Module.finrank ℝ (I → ℝ))⁻¹ *
        baseDensity P I κ u (r⁻¹ • (x + fun _ => (r-1)*c)) := by
  let m := scaleShift r c x
  let f := fun v => gaussianWave P I κ u (r • x) v * Complex.exp (Uniform.Cubic.pair
      (∑ j : I,canonicalTilt P I (selectSigns I u) κ (r • x) j * m j) (∑ j : I,v j*m j))
  have eq : scaleWave P F I κ c r u x = fun v => f (r • v) :=
    funext (scaleWave_point kp law fac rp c u x)
  have ev : (∫ v, f v) / ((2*Real.pi:ℝ):ℂ)^I.card = (baseDensity P I κ u (r • x - m):ℂ) :=
    wave_shift kp law fac u (r • x) m
  rw [Tiles.Inversion.density,eq,Measure.integral_comp_smul_of_nonneg volume f r (hR:=rp.le),
    Complex.real_smul,mul_div_assoc,ev,Complex.re_ofReal_mul,Complex.ofReal_re]
  simp [m,scaleShift]

theorem orthant_scale (I : Finset (Fin p)) (c : ℝ) {r : ℝ} (rp : 0 < r)
    (f : (I → ℝ) → ℝ) :
    (∫ x in Uniform.Cubic.orthant I (fun _ => c), (r ^ Module.finrank ℝ (I → ℝ))⁻¹ *
        f (r⁻¹ • (x + fun _ => (r-1)*c))) =
      ∫ x in Uniform.Cubic.orthant I (fun _ => c), f x := by
  let E := Uniform.Cubic.orthant I (fun _ => c)
  let m : I → ℝ := fun _ => (r-1)*c
  have eq (x : I → ℝ) : r⁻¹ • (x + m) ∈ E ↔ x ∈ E := by
    apply forall_congr'
    intro j
    simp only [m,Pi.smul_apply,smul_eq_mul,Pi.add_apply,lt_inv_mul_iff₀ rp]
    constructor <;> intro hh <;> linarith
  have hm := Uniform.Cubic.orthant_meas I (fun _ => c)
  rw [integral_const_mul,←integral_indicator hm,←integral_indicator hm]
  have hg : E.indicator (fun x => f (r⁻¹ • (x + m))) =
      fun x => E.indicator f (r⁻¹ • (x + m)) := by
    funext x
    simp only [Set.indicator,eq]
  rw [hg,integral_add_right_eq_self (fun x => E.indicator f (r⁻¹ • x)) m,
    Measure.integral_comp_inv_smul_of_nonneg volume _ rp.le,smul_eq_mul,inv_mul_cancel_left₀
      (pow_ne_zero _ rp.ne')]

theorem scale_mass (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    {r : ℝ} (rp : 0 < r) (c : ℝ) (I : Finset (Fin p)) :
    Tiles.fullMass I (fun _ => c) (scaleWave P F I κ c r) =
      ∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I (fun _ => c), baseDensity P I κ u x := by
  apply sum_congr rfl
  intro u _
  change (∫ x in Uniform.Cubic.orthant I (fun _ => c), Tiles.Inversion.density (scaleWave P F I κ c r u) x) = _
  simp_rw [scaleDensity kp law fac rp]
  exact orthant_scale I c rp _

end HD44.Six.Counts.SparseRank.Pop
