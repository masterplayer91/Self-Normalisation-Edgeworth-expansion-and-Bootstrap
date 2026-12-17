import SelfNormalized.Section827PopCF
import SelfNormalized.Section827PopMeas
import SelfNormalized.Section827PopObserved
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p]
variable {μ:Measure (RankPlane p)} {g:RankPlane p→ℂ}

theorem error_meas (P:RowLaw p) (n:ℕ):Measurable (error P n):=by
  have ac:=actual_meas P n
  have ba:=base_meas P n
  unfold error approx partialSum step blend
  fun_prop

theorem integrated [NeZero n] (std:standardRows P) (hm:momentBound P 3 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (ap:0<a) (ad:a≤damping b ρ) (un:0≤U) (wt:spectralWeight μ a m n U g) :
    Integrable (fun z=>g z*error P n z) μ ∧ (∫ z,‖g z*error P n z‖ ∂μ) ≤
     (bill P a/(n:ℝ)^2) * (U*(expCost a m+1)) := by
  obtain ⟨gm,gi,gb,gs⟩:=wt
  have bn:0≤bill P a/(n:ℝ)^2:=div_nonneg (bill_nn ..) (sq_nonneg _)
  have i:Integrable (fun z=>g z*error P n z) μ:=by
    refine (gi.const_mul (bill P a/(n:ℝ)^2)).mono'
      (gm.mul (error_meas P n)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_mul]
    have e:exp (-a*min (n:ℝ) (firstEnergy z))≤1:=by
      apply exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ap.le)
        (le_min (Nat.cast_nonneg _) (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))
    have h:=(cf_error (n:=n) std hm gap bp ru ap ad z).trans
      (mul_le_of_le_one_right (by positivity) e)
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
  refine ⟨i,?_⟩
  let H := fun z=>‖g z‖*freqAmp z^12
  have hh (z):0≤H z:=by unfold H;positivity
  have k : Integrable (fun z=>H z*exp (-a*firstEnergy z)) μ:=by
    have m:Measurable (fun z:RankPlane p=>exp (-a*firstEnergy z)):=by
      unfold firstEnergy;fun_prop
    refine gi.mono' (gi.aestronglyMeasurable.mul m.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hh z) (exp_pos _).le)]
    exact mul_le_of_le_one_right (hh z) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun _ _=>sq_nonneg _)))
  have d : Integrable (fun z=>H z*exp (-a*n)+H z*exp (-a*firstEnergy z)) μ :=
    (gi.mul_const _).add k
  refine (integral_mono i.norm (d.const_mul (bill P a/(n:ℝ)^2)) ?_).trans ?_
  · intro z
    change ‖g z*error P n z‖ ≤ bill P a/(n:ℝ)^2*(H z*exp (-a*n)+H z*exp (-a*firstEnergy z))
    rw [norm_mul]
    have l : exp (-a*min (n:ℝ) (firstEnergy z)) ≤ exp (-a*n)+exp (-a*firstEnergy z):=by
      rcases le_total (n:ℝ) (firstEnergy z) with s|s
      · rw [min_eq_left s];exact le_add_of_nonneg_right (exp_pos _).le
      rw [min_eq_right s];exact le_add_of_nonneg_left (exp_pos _).le
    exact (mul_le_mul_of_nonneg_left ((cf_error (n:=n) std hm gap bp ru ap ad z).trans
      (mul_le_mul_of_nonneg_left l (by positivity))) (norm_nonneg _)).trans_eq
        (by unfold H;ring)
  rw [integral_const_mul,integral_add (gi.mul_const _) k,integral_mul_const]
  refine mul_le_mul_of_nonneg_left ?_ bn
  have ee:(n:ℝ)^m*exp (-a*n)≤expCost a m:= by simpa using exp_to_power ap m 0 n
  refine (add_le_add (mul_le_mul_of_nonneg_right gb (exp_pos _).le) gs).trans ?_
  rw [mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left ee un]

#print axioms integrated
end SelfNormalized.TwoRunBounds.Pop
end
