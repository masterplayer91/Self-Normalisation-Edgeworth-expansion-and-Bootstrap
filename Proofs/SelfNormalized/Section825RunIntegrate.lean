import SelfNormalized.Section825RunDecay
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

/-- Polynomial growth in the first integral is permitted. Uniform
damping is only required in the second, in the numerator directions. -/
def spectralWeight (μ:Measure (RankPlane p)) (a:ℝ) (m n:ℕ) (U:ℝ) (g:RankPlane p→ℂ):Prop:=
  Measurable g ∧ Integrable (fun z=>‖g z‖*freqAmp z^12) μ ∧
    (∫z,‖g z‖*freqAmp z^12 ∂μ) ≤ U*(n:ℝ)^m ∧
    (∫z,‖g z‖*freqAmp z^12*exp (-a*firstEnergy z) ∂μ) ≤ U

def fourthTotal (ν:ProbabilityMeasure ℝ) (α:ℝ) (x:Fin n→Fin p→ℝ)
    (g:RankPlane p→ℂ) (z:RankPlane p):=
  ∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, ‖g z * mixedFourth ν α x D z‖

theorem fourth_integrated [NeZero n] (law:ν=runOneLaw ∨ ν=runTwoLaw)
    (ha:α∈Icc (0:ℝ) 1) {x:Fin n→Fin p→ℝ} (good:PathDamping (rawFeature p 4) a x)
    (ap:0<a) {μ:Measure (RankPlane p)} {m:ℕ} {U:ℝ} (un:0≤U)
    {g:RankPlane p→ℂ} (wt:spectralWeight μ a m n U g) :
    Integrable (fourthTotal ν α x g) μ ∧ (∫ z,fourthTotal ν α x g z ∂μ) ≤
     rowBill x * (U*(expCost a m+1)) := by
  obtain ⟨gm,gi,gb,gs⟩:=wt
  have i := (smooth_fourth_bound law ha x g gm μ gi).1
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
  refine (integral_mono i (d.const_mul (rowBill x)) ?_).trans ?_
  · intro z
    simp_rw [norm_mul,←Finset.mul_sum]
    have l : exp (-a*min (n:ℝ) (firstEnergy z)) ≤ exp (-a*n)+exp (-a*firstEnergy z):=by
      rcases le_total (n:ℝ) (firstEnergy z) with s|s
      · rw [min_eq_left s];exact le_add_of_nonneg_right (exp_pos _).le
      rw [min_eq_right s];exact le_add_of_nonneg_left (exp_pos _).le
    exact (mul_le_mul_of_nonneg_left ((mixed_decay law ha good ap z).trans
      (mul_le_mul_of_nonneg_left l (mul_nonneg (rowBill_nn _) (by positivity)))) (norm_nonneg _)).trans_eq
        (by unfold H;ring)
  rw [integral_const_mul,integral_add (gi.mul_const _) k,integral_mul_const]
  refine mul_le_mul_of_nonneg_left ?_ (rowBill_nn x)
  have ee:(n:ℝ)^m*exp (-a*n)≤expCost a m:= by simpa using exp_to_power ap m 0 n
  refine (add_le_add (mul_le_mul_of_nonneg_right gb (exp_pos _).le) gs).trans ?_
  rw [mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left ee un]

#print axioms fourth_integrated
end SelfNormalized.TwoRunBounds
end
