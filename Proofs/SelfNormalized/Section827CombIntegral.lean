import SelfNormalized.Section825RunIntegrate
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p : ℕ} {K:ℝ}

open SelfNormalized.WildWeights SelfNormalized.Cramer

/-- Integrating a polynomially weighted Fourier error against a spectral
weight. The exponential in n pays for frequencies above the design scale. -/
theorem comb_integral [NeZero n] [NeZero p] {a U B:ℝ} {μ:Measure (RankPlane p)} {m:ℕ}
    {g f:RankPlane p→ℂ} (ap:0<a) (un:0≤U) (bn:0≤B) (wt:spectralWeight μ a m n U g)
    (fm:Measurable f)
    (bd:∀z,‖f z‖ ≤ B * freqAmp z^12 * exp (-a*min (n:ℝ) (firstEnergy z))) :
    Integrable (fun z=>g z*f z) μ ∧
    (∫z,‖g z*f z‖ ∂μ) ≤ B * (U*(expCost a m+1)):=by
  obtain ⟨gm,gi,gb,gs⟩:=wt
  let H := fun z=>‖g z‖*freqAmp z^12
  have hh (z):0≤H z:=by unfold H;positivity
  have k : Integrable (fun z=>H z*exp (-a*firstEnergy z)) μ:=by
    have e:Measurable (fun z:RankPlane p=>exp (-a*firstEnergy z)):=by
      unfold firstEnergy;fun_prop
    refine gi.mono' (gi.aestronglyMeasurable.mul e.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hh z) (exp_pos _).le)]
    exact mul_le_of_le_one_right (hh z) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun _ _=>sq_nonneg _)))
  have d : Integrable (fun z=>H z*exp (-a*n)+H z*exp (-a*firstEnergy z)) μ :=
    (gi.mul_const _).add k
  have step (z:RankPlane p):
      ‖g z*f z‖≤B*(H z*exp (-a*n)+H z*exp (-a*firstEnergy z)):=by
    have l : exp (-a*min (n:ℝ) (firstEnergy z)) ≤ exp (-a*n)+exp (-a*firstEnergy z):=by
      rcases le_total (n:ℝ) (firstEnergy z) with s|s
      · rw [min_eq_left s];exact le_add_of_nonneg_right (exp_pos _).le
      rw [min_eq_right s];exact le_add_of_nonneg_left (exp_pos _).le
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ((bd z).trans
      (mul_le_mul_of_nonneg_left l (mul_nonneg bn (by positivity)))) (norm_nonneg _)).trans_eq
        (by unfold H;ring)
  have i:Integrable (fun z=>g z*f z) μ :=
    (d.const_mul B).mono' (gm.mul fm).aestronglyMeasurable (ae_of_all _ step)
  refine ⟨i,(integral_mono i.norm (d.const_mul B) step).trans ?_⟩
  rw [integral_const_mul,integral_add (gi.mul_const _) k,integral_mul_const]
  refine mul_le_mul_of_nonneg_left ?_ bn
  have ee:(n:ℝ)^m*exp (-a*n)≤expCost a m:= by simpa using exp_to_power ap m 0 n
  refine (add_le_add (mul_le_mul_of_nonneg_right gb (exp_pos _).le) gs).trans ?_
  rw [mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left ee un]

#print axioms comb_integral

end SelfNormalized.TwoRunBounds
end
