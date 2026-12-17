import HD44.MarkLFTilt
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
open scoped Classical
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B : ℝ} {P : RowLaw p}
variable {E Ω ι ι' : Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

open Mill Uniform.Cubic
open Wild45 (W₁ W₂ Weight phase phi)
variable {ν : ProbabilityMeasure ℝ}

theorem core4_bd : BD (core 4) := ⟨core_meas _,4,by norm_num,cap4⟩

theorem core4_sq (hw : Weight ν) (hv : ν = W₁ ∨ ν = W₂) :
    (∫ x,(core 4 x)^2 ∂(ν:Measure ℝ)) = 1 := by
  refine Eq.trans ?_ hw.square
  apply integral_congr_ae
  filter_upwards [support_id (law_bound hv)] with x hx
  rw [hx];rfl

theorem row_mean (hw : Weight ν) (hv : ν = W₁ ∨ ν = W₂) (a b : ℝ) :
    (∫ x,realRow a b x ∂(ν:Measure ℝ)) = 0 := by
  have i := core4_bd.sq.int (ν:Measure ℝ)
  have g : Integrable (fun x => (core 4 x)^2-1) (ν:Measure ℝ) := i.sub (integrable_const _)
  have c : (∫ x,a*core 4 x ∂(ν:Measure ℝ)) = 0 := centered_lin hw hv a
  unfold realRow
  rw [integral_add ((core4_bd.int _).const_mul _) (g.const_mul _),
    c,integral_const_mul,integral_sub i (integrable_const _),core4_sq hw hv]
  simp

theorem row_sq (hw : Weight ν) (hv : ν = W₁ ∨ ν = W₂) (a b : ℝ) :
    (∫ x,realRow a b x ^ 2 ∂(ν:Measure ℝ)) ≤ a^2 + (136*|a| *|b|+289*|b|^2) := by
  have bd (x) : realRow a b x ^ 2 ≤ a^2 * (core 4 x)^2 + (136*|a| *|b|+289*|b|^2) := by
    have g := pow_le_pow_left₀ (abs_nonneg _) (show |realRow a b x| ≤ |a| *|core 4 x|+|b| *17 by
      unfold realRow
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (capSq x) (abs_nonneg _))) 2
    rw [sq_abs,add_sq,mul_pow,sq_abs,sq_abs] at g
    linarith only [g,mul_le_mul_of_nonneg_left (cap4 x) (show 0 ≤ |a| *|b| by positivity)]
  have i := (core4_bd.sq.int (ν:Measure ℝ)).const_mul (a^2)
  refine (integral_mono ((real_bd a b).sq.int _) (i.add (integrable_const _)) bd).trans_eq ?_
  simp only [Pi.add_apply,integral_add i (integrable_const _),integral_const_mul,core4_sq hw hv,
    integral_const,measureReal_univ_eq_one,one_smul,mul_one]

theorem row_third (hb : |b| ≤ 1) (a x : ℝ) :
    |realRow a b x|^3 ≤ 256*|a|^3 + 19652*|b|^2 := by
  have h := mul_nonneg (show 0 ≤ |a| *4+|b| *17 by positivity)
    (sq_nonneg (|a| *4-|b| *17))
  refine (pow_le_pow_left₀ (abs_nonneg _) (real_cap a b x) 3).trans ?_
  linarith only [h,mul_le_mul_of_nonneg_left hb (sq_nonneg |b|)]

def cost (a : ℝ) (m : ℝ) := a^2/2 +
  21*(a^2*min 1 |a|) + 68*|a| *m + 145*m^2 +
  (1+exp 21)*(256*(a^2*min 1 |a|)+19652*m^2)

theorem row_mgf (hw : Weight ν) (hv : ν = W₁ ∨ ν = W₂)
    (hm : |b| ≤ M) (hn : M ≤ 1) (a : ℝ) :
    Mill.Z (ν:Measure ℝ) (realRow a b) ≤ exp (cost a M) := by
  have hb := hm.trans hn
  have mp := (abs_nonneg _).trans hm
  have sqb := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rcases le_total |a| 1 with ha|ha
  · have e := mgf_linear (ν:Measure ℝ) (real_bd a b)
      (fun x => (real_cap a b x).trans (show |a| *4+|b| *17 ≤ 21 by linarith)) (row_third hb a)
    rw [row_mean hw hv] at e
    refine e.trans (exp_le_exp.mpr ?_)
    unfold cost
    rw [min_eq_right ha,show |a|^3 = a^2*|a| by rw [pow_succ,sq_abs]]
    linarith only [row_sq hw hv a b,sqb,sq_nonneg M,
      mul_le_mul_of_nonneg_left sqb (exp_nonneg 21),mul_le_mul_of_nonneg_left hm (abs_nonneg a),
      show 0 ≤ a^2 * |a| by positivity]
  · have h : |a| *4+|b| *17 ≤ 21*a^2 := by nlinarith [sq_abs a]
    refine (integral_mono ((real_bd a b).ex.int _) (integrable_const (exp (cost a M))) ?_).trans_eq (by simp)
    intro x
    apply exp_le_exp.mpr
    refine ((le_abs_self _).trans ((real_cap a b x).trans h)).trans ?_
    unfold cost
    rw [min_eq_left ha]
    linarith only [sq_nonneg a, sq_nonneg M, show 0 ≤ |a| *M by positivity,
      show 0 ≤ (1+exp 21)*(256*(a^2*1)+19652*M^2) by positivity]

end HD44.Six.MarkLF
