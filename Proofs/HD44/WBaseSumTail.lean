import HD44.WBaseSumEnergy
import HD44.WBaseFreqLower
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open TrialPoly (innerBall ball_meas)
open Winner (freq)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ T q t G R η : ℝ}
variable {s d θ : Vec p} {x : I → ℝ}

namespace BaseSum

def cost (K κ : ℝ) := K+1+√(Real.pi/(κ/4))

theorem bounded_size (r : Regime n p M κ) (io : I.card ≤ order n p) :
    (I.card:ℝ) ≤ Dsize n p := by
  have c : (I.card:ℝ) ≤ (⌈logInv n p⌉₊:ℝ)+1 := by
    exact_mod_cast io.trans (order_bounds n p).2
  have g := Nat.ceil_lt_add_one (show 0 ≤ logInv n p from zero_le_one.trans r.large)
  linarith only [c,g,r.large,(Uniform.Cubic.log_dim_room (n:=n) (p:=p)).2]

theorem meas (Y : Rows n p) (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) :
    Measurable (baseDensity Y I κ u) := by
  have m (j : Fin p) := Uniform.Cubic.extend_meas I j
  have c := (canonicalTilt Y I (selectSigns I u) κ).continuous.measurable
  unfold baseDensity gaussEnvelope
  fun_prop

theorem point (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (des : Mill.design P M Y) (io : I.card ≤ order n p)
    (u : I → Bool) (x : I → ℝ) (lp : 0 < len I x) :
    |baseDensity Y I κ u x| ≤ exp (cost K κ*((I.card:ℝ)*Dsize n p) -
      √(I.card:ℝ)*√(Dsize n p)*len I x) := by
  have cl := close_trimmed r.small des mn (by norm_num : (1:ℝ) ≤ 4)
  have sm : widthGram n p M 4 ≤ 1 := r.cap.trans (by norm_num)
  have reg : Correction.Regular P M Y :=
    ⟨mn,des,r.small,r.large,sm,from_design law.std mn des r.small sm⟩
  obtain ⟨ht,th,_⟩ := canonicalTilt_spec mn kp law r cl io (fun i _ => select_abs I u i) x
  have e := energy_lower reg law.spec (bounded_size r io) (select_abs I u) ht th lp
  have pref : (√(Real.pi/(κ/4))) ^ I.card ≤
      exp (√(Real.pi/(κ/4))*((I.card:ℝ)*Dsize n p)) := by
    rw [mul_left_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (sqrt_nonneg _)
      ((le_mul_of_one_le_right (sqrt_nonneg _) size_lb).trans
        ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))) _
  rw [abs_of_nonneg (baseDensity_nn ..),baseDensity]
  refine (div_le_self (mul_nonneg (exp_pos _).le (integral_nonneg fun _ => (exp_pos _).le))
    (one_le_pow₀ (by linarith [Real.two_le_pi]))).trans ?_
  refine (mul_le_mul (exp_le_exp.mpr e) ((base_freq_upper mn kp law r cl io u).trans pref)
    (integral_nonneg fun _ => (exp_pos _).le) (exp_pos _).le).trans_eq ?_
  rw [←exp_add,cost]
  congr 1
  ring

theorem outside (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (des : Mill.design P M Y) (ne : I.Nonempty)
    (io : I.card ≤ order n p) (u : I → Bool) (y : Vec p) (hr : 1 ≤ R)
    (gp : 2*(cost K κ+G+4) ≤ R) :
    (∫ x in Uniform.Cubic.orthant I y \ innerBall n I R, |baseDensity Y I κ u x|) ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) :=
  radial_orthant ne hr gp (meas Y I κ u) (point mn kp law r des io u) y

end BaseSum

end HD44.Six.Counts.SparseRank.Tiles
