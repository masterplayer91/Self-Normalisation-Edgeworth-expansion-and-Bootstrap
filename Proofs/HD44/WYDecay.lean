import HD44.WXGaussian
import HD44.WBaseFreqLower
import HD44.WBaseSumEnergy
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ C : ℝ}
variable {s θ : Vec p} {x : I → ℝ}

def waveDecay (C K κ : ℝ) := C + 50*(K+1) + 100/κ

theorem waveDecay_nn (cn : 0 ≤ C) (kn : 0 ≤ K) (kp : 0 < κ) : 0 ≤ waveDecay C K κ := by
  unfold waveDecay
  positivity

namespace BaseSum

theorem strong_spatial (reg : Correction.Regular P M Y) (sp : spectralBounds P κ K)
    (kn : 0 ≤ K) (size : (I.card:ℝ) ≤ Dsize n p) (ss : ∀ j, |s j| = 1)
    (ht : On θ I) (th : Through Y I s θ (extendI I x)) :
    -(∑ i,θ i*extendI I x i)/2 ≤ 50*(K+1) * ((I.card:ℝ)*Dsize n p) -
      10*√(I.card:ℝ)*√(Dsize n p)*len I x := by
  rcases lt_or_eq_of_le (show 0 ≤ len I x from sqrt_nonneg _) with lp|lz
  · obtain ⟨d,hd,de,dx⟩ := spatial_tilt n lp
    let a : Vec p := fun i => 10 * d i
    have ha : On a I := fun i hi => by simp [a,hd i hi]
    have ae : (∑ j,a j^2) = 100*((I.card:ℝ)*Dsize n p) := by
      simp only [a,mul_pow,←mul_sum,de]
      ring
    have ax : (∑ j,a j*extendI I x j) = 10*(√(I.card:ℝ)*√(Dsize n p)*len I x) := by
      simp only [a,mul_assoc,←mul_sum,dx]
    have bound : MarkLF.quadratic Y (signDir s a) ≤ (K+1)*(100*((I.card:ℝ)*Dsize n p)) := by
      rw [←MarkLF.freq_quad]
      simpa only [Uniform.Cubic.sign_norm ss,ae] using
        Uniform.Cubic.freq_energy reg sp (Uniform.Cubic.sign_on s ha) size
    have h : 0 ≤ MarkLF.quadratic Y (signDir s (a-θ)) := by
      rw [← MarkLF.freq_quad]; positivity
    rw [quadratic_diff,paired ha th,ax,energy_at ht th] at h
    linarith only [bound,h]
  · have dn := zero_le_one.trans (size_lb (n:=n) (p:=p))
    rw [←lz,mul_zero,sub_zero]
    exact le_trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (nonneg_at ht th))
      (by norm_num)) (by positivity)

theorem strong_fourier (kp : 0 < κ) (v : I → ℝ) :
    -(κ/4)*len I v^2 ≤ 100/κ * ((I.card:ℝ)*Dsize n p) -
      10*√(I.card:ℝ)*√(Dsize n p)*len I v := by
  let a := √(I.card:ℝ)*√(Dsize n p)
  have a2 : a^2 = (I.card:ℝ)*Dsize n p := by
    unfold a
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (zero_le_one.trans size_lb)]
  have h := div_nonneg (sq_nonneg (κ*len I v - 20*a)) (by positivity : 0 ≤ 4*κ)
  rw [show (κ*len I v - 20*a)^2 / (4*κ) =
      κ/4*len I v^2 + 100/κ*a^2 - 10*a*len I v by field_simp; ring,a2] at h
  unfold a at h
  linarith only [h]

theorem polynomial (cn : 0 ≤ C) (x v : I → ℝ) :
    C^I.card * (1+len I x+len I v)^9 ≤
      exp (C*((I.card:ℝ)*Dsize n p) + 9*(len I x+len I v)) := by
  have xn : 0 ≤ len I x := sqrt_nonneg _
  have vn : 0 ≤ len I v := sqrt_nonneg _
  have b : 1+len I x+len I v ≤ exp (len I x+len I v) := by
    linarith only [add_one_le_exp (len I x + len I v)]
  have k : C ≤ exp (C*Dsize n p) :=
    (le_mul_of_one_le_right cn size_lb).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine (mul_le_mul (pow_le_pow_left₀ cn k I.card)
    (pow_le_pow_left₀ (by positivity) b 9) (by positivity) (by positivity)).trans_eq ?_
  rw [←exp_nat_mul,←exp_nat_mul,←exp_add]
  push_cast
  ring_nf

end BaseSum

theorem wave_decay (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (law : Laws P M κ K b ρ) (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y))
    (reg : Correction.Regular P M Y) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (size : (I.card:ℝ) ≤ Dsize n p) (cn : 0 ≤ C) (u : I → Bool) (x v : I → ℝ)
    {z : ℂ} (bd : ‖z‖ ≤ C^I.card * (1+len I x+len I v)^9) :
    ‖gaussianWave Y I κ u x v * z‖ ≤
      exp (waveDecay C K κ *((I.card:ℝ)*Dsize n p) -
        √(I.card:ℝ)*√(Dsize n p)*len I x - √(I.card:ℝ)*√(Dsize n p)*len I v) := by
  obtain ⟨ht,th,_⟩ := canonicalTilt_spec mn kp law r cl io (fun i _ => select_abs I u i) x
  have a := BaseSum.strong_spatial reg law.spec kn size (select_abs I u) ht th
  have b := BaseSum.strong_fourier (n:=n) kp v
  have k : 1 ≤ √(I.card:ℝ)*√(Dsize n p) := one_le_mul_of_one_le_of_one_le
    (one_le_sqrt.mpr (by exact_mod_cast ne.card_pos)) (one_le_sqrt.mpr size_lb)
  have xk := le_mul_of_one_le_left (show 0 ≤ len I x from sqrt_nonneg _) k
  have vk := le_mul_of_one_le_left (show 0 ≤ len I v from sqrt_nonneg _) k
  rw [norm_mul,gaussianWave,norm_mul,gaussEnvelope,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (base_freq_major mn kp law r cl io u v)
    (exp_pos _).le) (bd.trans (BaseSum.polynomial (n:=n) cn x v)) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [←exp_add,←exp_add,exp_le_exp,waveDecay]
  linarith only [a,b,xk,vk]

end HD44.Six.Counts.SparseRank.Tiles
