import HD44.WBaseFreqLower
import HD44.WBase
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs)
open Winner (freq)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ : ℝ}


open TrialPoly (innerBall ball_meas radial_volume)
open Uniform.Cubic (len len_sq)
variable {R T H G : ℝ}


namespace BaseFreq
def kernel (Y : Rows n p) (I : Finset (Fin p)) (u : I → Bool) (v : I → ℝ) :=
  exp (-(∑ l, (∑ j : I, (selectSigns I u j * trim Y l j / √(n:ℝ)) * v j)^2)/2)

theorem kernel_meas (Y : Rows n p) (I : Finset (Fin p)) (u : I → Bool) :
    Measurable (kernel Y I u) := by
  unfold kernel
  fun_prop

theorem kernel_tail (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (ne : I.Nonempty) (hp : 1 ≤ H) (hg : 2*(κ⁻¹ + G + 4) ≤ H)
    (u : I → Bool) :
    (∫ v in (innerBall n I H)ᶜ,kernel Y I u v) ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  have nn (v : I → ℝ) : |kernel Y I u v| = kernel Y I u v := abs_of_nonneg (exp_nonneg _)
  have p (v : I → ℝ) (_ : 0 < len I v) :
      |kernel Y I u v| ≤ exp (κ⁻¹*((I.card:ℝ)*Dsize n p) -
        √(I.card:ℝ)*√(Dsize n p)*len I v) := by
    rw [nn]
    refine (base_freq_major mn kp law r cl io u v).trans (exp_le_exp.mpr ?_)
    have dx := zero_le_one.trans (size_lb (n:=n) (p:=p))
    have sq : (√(I.card:ℝ)*√(Dsize n p))^2 = I.card * Dsize n p := by
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt dx]
    rw [←sq]
    field_simp
    rw [le_div_iff₀ kp]
    linarith only [sq_nonneg (κ*len I v - 2*(√(I.card:ℝ)*√(Dsize n p)))]
  simpa only [nn] using radial_tail ne hp hg (kernel_meas Y I u) p

theorem envelope_cap (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) (x : I → ℝ) : gaussEnvelope Y I κ u x ≤ 1 := by
  obtain ⟨ht,th,_⟩ := canonicalTilt_spec mn kp law r cl io (fun i _ => select_abs I u i) x
  exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (nonneg_at ht th)) (by norm_num))

theorem integrated_gap (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (ne : I.Nonempty) (hp : 1 ≤ H) (hg : 2*(κ⁻¹ + G + 4) ≤ H)
    (u : I → Bool) {E : Set (I → ℝ)} (fe : volume E < ⊤) :
    |(∫ x in E,baseDensity Y I κ u x) - (∫ x in E,truncBase Y I κ H u x)| ≤
      ∫ _x in E,exp (-G*((I.card:ℝ)*Dsize n p)) := by
  let e := gaussEnvelope Y I κ u
  let f := kernel Y I u
  let B := innerBall n I H
  let c := (2*Real.pi)^I.card
  have fi : Integrable f := base_freq_integrable mn kp law r cl io u
  have ep : 0 ≤ ∫ x in E,e x := integral_nonneg fun _ => exp_nonneg _
  have fp : 0 ≤ ∫ v in Bᶜ,f v := integral_nonneg fun _ => exp_nonneg _
  have cn : 1 ≤ c :=
    one_le_pow₀ (by linarith only [Real.two_le_pi] : 1 ≤ 2*Real.pi)
  have bound : (∫ x in E,e x) ≤ volume.real E := by
    have i : IntegrableOn (fun _ => (1:ℝ)) E := integrableOn_const.mpr (.inr fe)
    have z := integral_mono_of_nonneg (ae_of_all _ (fun _ => exp_nonneg _)) i
      (ae_of_all _ (envelope_cap mn kp law r cl io u))
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using z
  change |(∫ x in E,e x*(∫ v,f v)/c) - (∫ x in E,e x*(∫ v in B,f v)/c)| ≤ _
  rw [integral_div,integral_div,integral_mul_const,integral_mul_const,←sub_div,←mul_sub,
    ←integral_add_compl (s:=B) (ball_meas n I H) fi,add_sub_cancel_left,
    abs_of_nonneg (div_nonneg (mul_nonneg ep fp) (zero_le_one.trans cn)),
    setIntegral_const,smul_eq_mul]
  exact (div_le_self (mul_nonneg ep fp) cn).trans
    (mul_le_mul bound (kernel_tail mn kp law r cl io ne hp hg u) fp measureReal_nonneg)

end BaseFreq

end HD44.Six.Counts.SparseRank.Tiles
