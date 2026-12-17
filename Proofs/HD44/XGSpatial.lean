import HD44.XGDef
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
def mixed (P : RowLaw p) (s d θ : Vec p) :=
  (∑ i,∑ j,signDir s d i * correl P i j * signDir s θ j)

theorem mixed_symm (P : RowLaw p) (s d θ : Vec p) :
    mixed P s d θ = mixed P s θ d := by
  unfold mixed
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [GaussianPair.corr_symm P j i]
  ring

theorem paired (hd : On d I) (th : Through P I s θ (extendI I x)) :
    mixed P s d θ = ∑ i,d i*extendI I x i := by
  unfold mixed
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ I
  · rw [←th i hi,mul_sum]
    exact sum_congr rfl fun j _ => by simp only [signDir]; ring
  simp [signDir,hd i hi]

theorem quadratic_diff (P : RowLaw p) (s d θ : Vec p) :
    quadratic P (signDir s (d - θ)) =
      quadratic P (signDir s d) + quadratic P (signDir s θ) - 2*mixed P s d θ := by
  rw [two_mul, mixed_symm P s d θ]
  conv_rhs => rhs;rhs;rw [mixed_symm]
  unfold quadratic mixed
  simp only [←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun j _ => by simp only [Pi.sub_apply,signDir]; ring

theorem spatial (kp : 0 < κ) (law : Laws P M κ K b ρ) (ss : ∀ j, |s j| = 1)
    (ht : On θ I) (th : Through P I s θ (extendI I x)) :
    (1+|K|)⁻¹ * len I x ^ 2 ≤ ∑ i, θ i * extendI I x i := by
  let a := (1+|K|)⁻¹
  let d := a • extendI I x
  have hd : On d I := by
    intro i hi
    simp [d,extendI,hi]
  have hsq : (∑ i, extendI I x i ^ 2) = len I x ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm
  have md : ∑ i,d i * extendI I x i = a * len I x ^ 2 := by
    simp only [d,Pi.smul_apply,smul_eq_mul,mul_assoc,←sq,←mul_sum,hsq]
  have de : ∑ i,d i ^ 2 = a^2 * len I x ^ 2 := by
    simp only [d,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum,hsq]
  have b : quadratic P (signDir s d) ≤ (1+|K|) * ∑ i, signDir s d i ^ 2 :=
    (law.spec _).2.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) (by positivity))
  rw [Uniform.Cubic.sign_norm ss,de,←mul_assoc,show (1+|K|) * a^2 = a by
    rw [sq,←mul_assoc]; unfold a; rw [mul_inv_cancel₀ (by positivity),one_mul]] at b
  have h : 0 ≤ quadratic P (signDir s (d - θ)) :=
    le_trans (by positivity) (law.spec _).1
  rw [quadratic_diff,paired hd th,md,energy_at ht th] at h
  change a * len I x ^ 2 ≤ _
  linarith only [h,b]

end HD44.Six.Counts.SparseRank.Pop
