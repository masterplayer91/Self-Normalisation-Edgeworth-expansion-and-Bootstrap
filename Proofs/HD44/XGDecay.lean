import HD44.XGGrowth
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

open TrialPoly (innerBall)
open Tiles (jointScale jointScale_one)
def decayCost (C K κ : ℝ) := C + 100/(1+|K|)⁻¹ + 100/κ

theorem wave_decay (n : ℕ) [NeZero n] (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (ne : I.Nonempty) {C : ℝ} (cn : 0 ≤ C) (u : I → Bool) (x v : I → ℝ)
    {z : ℂ} (bd : ‖z‖ ≤ C^I.card * jointScale I x v^9) :
    ‖gaussianWave P I κ u x v * z‖ ≤
      exp (decayCost C K κ *((I.card:ℝ)*Dsize n p) -
        √(I.card:ℝ)*√(Dsize n p)*len I x - √(I.card:ℝ)*√(Dsize n p)*len I v) := by
  obtain ⟨ht,th,_⟩ := canonicalTilt_spec kp law I (fun i _ => select_abs I u i) x
  have a := spatial kp law (select_abs I u) ht th
  have ax := Tiles.BaseSum.strong_fourier (n:=n) (by positivity : 0 < (1+|K|)⁻¹) x
  have an := mul_nonneg (by positivity : 0 ≤ (1+|K|)⁻¹) (sq_nonneg (len I x))
  have b := Tiles.BaseSum.strong_fourier (n:=n) kp v
  have k : 1 ≤ √(I.card:ℝ)*√(Dsize n p) := one_le_mul_of_one_le_of_one_le
    (one_le_sqrt.mpr (by exact_mod_cast ne.card_pos)) (one_le_sqrt.mpr size_lb)
  have xk := le_mul_of_one_le_left (show 0 ≤ len I x from sqrt_nonneg _) k
  have vk := le_mul_of_one_le_left (show 0 ≤ len I v from sqrt_nonneg _) k
  rw [norm_mul,gaussianWave,norm_mul,gaussEnvelope,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (base_freq_major kp law u v)
    (exp_pos _).le) (bd.trans (Tiles.BaseSum.polynomial (n:=n) cn x v)) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [←exp_add,←exp_add,exp_le_exp,decayCost]
  linarith only [a,ax,an,b,xk,vk]

theorem popWave_decay (kp : 0 < κ) (G : ℝ) :
    ∃ A : ℝ, ∀ {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {F : Mat p}
      {q t : ℝ} {I : Finset (Fin p)}, Laws P M κ K b ρ → I.Nonempty →
      (∀ u x v, x ∈ innerBall n I 1 → v ∈ innerBall n I 1 →
        ‖probeScalar n P F q t I κ u (x,v)‖ ≤ exp (G*I.card)) →
      ∀ u, Tiles.Inversion.Decay n A (popWave n P F q t I κ u) ∧
        Tiles.Inversion.Decay n A (gaussianWave P I κ u) := by
  let C := 6^7*exp |G|
  have cn : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp (abs_nonneg _))
  refine ⟨decayCost C K κ,?_⟩
  intro n p _ _ P F q t I law ne bd u
  constructor
  · exact fun x v => wave_decay n kp law ne (zero_le_one.trans cn) u x v
      (polynomial_bound (formulaAll n P F q t I κ u) ne (bd u) x v)
  intro x v
  have h1 : ‖(1:ℂ)‖ ≤ C^I.card*jointScale I x v^9 := by
    rw [norm_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ cn) (one_le_pow₀ (jointScale_one I x v))
  simpa only [mul_one] using wave_decay n kp law ne (zero_le_one.trans cn) u x v h1

end HD44.Six.Counts.SparseRank.Pop
