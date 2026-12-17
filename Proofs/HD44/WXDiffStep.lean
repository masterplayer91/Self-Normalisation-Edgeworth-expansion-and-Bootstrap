import HD44.WXSymbolDef
import HD44.JointTails
import Mathlib.Analysis.Calculus.ParametricIntegral
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Wild45 (W₁ W₂)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

namespace SlotDiff

abbrev Cvec (n : ℕ) := Fin n → ℂ

def marked (w : Vec n) : Cvec n →L[ℂ] ℂ :=
  ∑ i : Fin n, ((w i : ℂ)^2-1) • (ContinuousLinearMap.proj i : Cvec n →L[ℂ] ℂ)

theorem marked_eval (w : Vec n) (v : Cvec n) :
    marked w v = ∑ i, v i * ((w i:ℂ)^2-1) := by
  simp [marked,ContinuousLinearMap.sum_apply,mul_comm]

theorem marked_cont (n : ℕ) : Continuous (marked (n:=n)) := by
  unfold marked
  fun_prop

theorem compact_support (hv : ν = W₁ ∨ ν = W₂) :
    ∀ᵐ w ∂sample ν n, w ∈ Metric.closedBall (0 : Vec n) 4 := by
  have h : ∀ᵐ z ∂(ν:Measure ℝ), |z| ≤ 4 := by
    rcases hv with rfl|rfl
    · exact Mill.support1
    · exact Mill.support2
  have hc : ∀ᵐ w ∂sample ν n, ∀ i, |w i| ≤ 4 :=
    ae_all_iff.mpr fun i => (sample_row_preserving ν i).quasiMeasurePreserving.ae h
  filter_upwards [hc] with w hw
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  exact hw

theorem continuous_int {E : Type} [NormedAddCommGroup E]
    (hv : ν = W₁ ∨ ν = W₂) {F : Vec n → E} (cf : Continuous F) :
    Integrable F (sample ν n) := by
  obtain ⟨B,hb⟩ := (isCompact_closedBall (0 : Vec n) 4).exists_bound_of_continuousOn
    cf.continuousOn
  exact Integrable.mono' (integrable_const B) cf.aestronglyMeasurable
    ((compact_support hv).mono hb)

def tilted (h : Vec n → ℂ) (b : Cvec n) (w : Vec n) :=
  h w * Complex.exp (marked w b)

def differential (h : Vec n → ℂ) (b : Cvec n) (w : Vec n) : Cvec n →L[ℂ] ℂ :=
  tilted h b w • marked w

variable {h : Vec n → ℂ}

theorem tilted_cont (ch : Continuous h) (b : Cvec n) : Continuous (tilted h b) :=
  ch.mul (Complex.continuous_exp.comp ((marked_cont n).clm_apply continuous_const))

theorem differential_cont (ch : Continuous h) :
    Continuous (fun z : Cvec n × Vec n => differential h z.1 z.2) :=
  ((ch.comp continuous_snd).mul (Complex.continuous_exp.comp
    (((marked_cont n).comp continuous_snd).clm_apply continuous_fst))).smul
      ((marked_cont n).comp continuous_snd)

theorem slot_deriv (hv : ν = W₁ ∨ ν = W₂) (ch : Continuous h) (b : Cvec n) :
    HasFDerivAt (fun c => ∫ w, tilted h c w ∂sample ν n)
      (∫ w, differential h b w ∂sample ν n) b := by
  have compact := (isCompact_closedBall b 1).prod (isCompact_closedBall (0 : Vec n) 4)
  obtain ⟨B,hb⟩ := compact.exists_bound_of_continuousOn (differential_cont ch).continuousOn
  have dc : Continuous (differential h b) :=
    (differential_cont ch).comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=tilted h) (F':=differential h) (bound:=fun _ => B) zero_lt_one
    (Eventually.of_forall fun c => (tilted_cont ch c).aestronglyMeasurable)
    (continuous_int hv (tilted_cont ch b)) dc.aestronglyMeasurable ?_ (integrable_const _) ?_
  · filter_upwards [compact_support hv] with w hw
    intro c hc
    exact hb (c,w) ⟨Metric.ball_subset_closedBall hc,hw⟩
  · refine Eventually.of_forall fun w c _ => ?_
    simpa only [tilted,differential,smul_smul] using
      ((marked w).hasFDerivAt (x:=c)).cexp.const_mul (h w)

theorem slot_step (hv : ν = W₁ ∨ ν = W₂) (ch : Continuous h) (v : Cvec n) :
    symbolD v (fun b => ∫ w, tilted h b w ∂sample ν n) =
      fun b => ∫ w, tilted (fun z => h z * marked z v) b w ∂sample ν n := by
  funext b
  have dc : Continuous (differential h b) :=
    (differential_cont ch).comp (continuous_const.prodMk continuous_id)
  rw [symbolD,(slot_deriv hv ch b).fderiv,ContinuousLinearMap.integral_apply (continuous_int hv dc)]
  exact integral_congr_ae (Eventually.of_forall fun w => by
    simp only [differential,ContinuousLinearMap.smul_apply,smul_eq_mul,tilted]
    ring)

end SlotDiff

end HD44.Six.Counts.SparseRank.Tiles
