import SelfNormalized.Section838FouRelative
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit
variable {κ c:ℝ}
theorem fit_decay_pos (cp : 0 < c) (kp : 0 < κ) : 0 < fitDecay c κ :=
  mul_pos (lt_min (by norm_num) (by positivity)) (by positivity)

namespace One.Refit
open Section811
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)
theorem refit_strip (wt:weightClass ν B) (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    {I:Finset (Fin n)} {T d:ℝ} (g:Geometry (centeredDesign J x) I B T (κ/8))
    (tp:0<T) (ts:|t|≤T/2) (j:Fin k) (s:ℝ) (dp:0<d) :
    (sample ν n).real {w| |refitTrial P F J x t r α w j-s|≤d} ≤
      fitStripPrice (fitDecay (exp (-2)*c) κ) T d:=by
  have hm:Measurable (fun w=>refitTrial P F J x t r α w j):=
    (measurable_pi_apply j).comp (continuous_trial P F J x t r α).measurable
  let μ:=(sample ν n).map (fun w=>refitTrial P F J x t r α w j)
  haveI:IsProbabilityMeasure μ:=isProbabilityMeasure_map hm.aemeasurable
  have dmp(u:ℝ):‖charFun μ u‖≤exp (-(fitDecay (exp (-2)*c) κ)*min (u^2) (T^2)):=by
    exact axis_plateau P F J x t r α wt kp cp gap g tp j u
  have e:=SelfNormalized.WildFourier.interval_from_fourier_plateau μ
    (fit_decay_pos (by positivity:0<exp (-2)*c) kp) dmp s d dp
  unfold μ at e
  rw [map_measureReal_apply hm (by apply measurableSet_le <;> fun_prop)] at e
  exact e

#print axioms refit_strip


theorem actual_remove (wt:weightClass ν B) (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    {I:Finset (Fin n)} {T d:ℝ} (g:Geometry (centeredDesign J x) I B T (κ/8))
    (tp:0<T) (ts:|t|≤T/2) (q:Vec k) (dp:0<d) {v:ℝ≥0} (hv:v≠0) :
    |actual P F J x t r α ν q - smoothed P F J x t r α ν v q| ≤
    √(k*fitStripPrice (fitDecay (exp (-2)*c) κ) T d)+k*(v/d^2):=by
  have e:=noise_removal (sample ν n) (fun _=>1) measurable_const (memLp_const 1)
    (refitTrial P F J x t r α) (continuous_trial P F J x t r α).measurable hv q dp
  rw [setIntegral_const,smul_eq_mul,mul_one] at e
  simp only [one_pow,integral_const,measureReal_univ_eq_one,smul_eq_mul,mul_one,
    Real.sqrt_one,one_mul] at e
  refine e.trans (add_le_add_right (sqrt_le_sqrt ?_) _)
  simpa using sum_le_sum (s:=univ) (fun j _=>
    refit_strip P F J x t r α wt kp cp gap g tp ts j (q j) dp)


/-- Comparison of the raw discrepancy to the two smoothed probabilities,
with no premise on the smoothed error. -/
theorem remove_smoothing (data:dataClass P M κ U) (wt:weightClass ν B)
    (kp:0<κ) (cp:0<c) (gap:Gap3 ν c) (A : Fin k → Vec p)
    (fac:∀j l,(∑i,A j i*A l i)=pop J P j l)
    {I:Finset (Fin n)} {T d:ℝ} (g:Geometry (centeredDesign J x) I B T (κ/8))
    (tp:0<T) (ts:|t|≤T/2) (q:Vec k) (dp:0<d) {v:ℝ≥0} (hv:v≠0) :
    |actual P F J x t r α ν q - approximation P F J x t r α ν A q| ≤
      |smoothed P F J x t r α ν v q - model P F J x t r α ν A v q| +
        smoothingCost P F J x t r α ν A c κ T d v := by
  have a:=actual_remove P F J x t r α wt kp cp gap g tp ts q dp hv
  have m:=model_remove P F J x t r α ν data A fac q dp hv
  rw [abs_sub_comm] at m
  refine (abs_sub_le _ (smoothed P F J x t r α ν v q) _).trans ?_
  refine (add_le_add a ((abs_sub_le _ (model P F J x t r α ν A v q) _).trans (add_le_add le_rfl m))).trans_eq ?_
  unfold smoothingCost;ring

#print axioms remove_smoothing
end One.Refit
end EvenFit
end OrdinaryWildThreeHalves
