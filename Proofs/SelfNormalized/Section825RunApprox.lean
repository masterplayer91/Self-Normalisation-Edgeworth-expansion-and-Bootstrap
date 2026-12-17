import SelfNormalized.Section825RunThird
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

variable [NeZero p]
theorem third_integrated [NeZero n] (law:ν=runOneLaw ∨ ν=runTwoLaw)
    {x:Fin n→Fin p→ℝ} (good:PathDamping (rawFeature p 4) a x) (ap:0<a)
    {μ:Measure (RankPlane p)} {m:ℕ} {U:ℝ} (un:0≤U)
    {g:RankPlane p→ℂ} (wt:spectralWeight μ a m n U g) :
    Integrable (fun z=>g z*thirdError ν x z) μ ∧ (∫ z,‖g z*thirdError ν x z‖ ∂μ) ≤
     (4*rowBill x) * (U*(expCost a m+1)) := by
  obtain ⟨gm,gi,gb,gs⟩:=wt
  have i := (third_integrable law x gm gi).1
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
  refine (integral_mono i.norm (d.const_mul (4*rowBill x)) ?_).trans ?_
  · intro z
    change ‖g z*thirdError ν x z‖ ≤ 4*rowBill x*(H z*exp (-a*n)+H z*exp (-a*firstEnergy z))
    rw [norm_mul]
    have l : exp (-a*min (n:ℝ) (firstEnergy z)) ≤ exp (-a*n)+exp (-a*firstEnergy z):=by
      rcases le_total (n:ℝ) (firstEnergy z) with s|s
      · rw [min_eq_left s];exact le_add_of_nonneg_right (exp_pos _).le
      rw [min_eq_right s];exact le_add_of_nonneg_left (exp_pos _).le
    exact (mul_le_mul_of_nonneg_left ((third_decay law good ap z).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l
        (mul_nonneg (rowBill_nn _) (by positivity))) (by norm_num))) (norm_nonneg _)).trans_eq
        (by unfold H;ring)
  rw [integral_const_mul,integral_add (gi.mul_const _) k,integral_mul_const]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (rowBill_nn x))
  have ee:(n:ℝ)^m*exp (-a*n)≤expCost a m:= by simpa using exp_to_power ap m 0 n
  refine (add_le_add (mul_le_mul_of_nonneg_right gb (exp_pos _).le) gs).trans ?_
  rw [mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left ee un]

#print axioms third_integrated
end SelfNormalized.TwoRunBounds
end
