import Wild45.Moving
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

namespace Design
def scale (p : Design) := √(p.marked^2 + p.var)
theorem scale_lim (u : ℝ) : Tendsto scale (near u) (𝓝 (√(1+u^2))) := by
  rw [add_comm]
  exact (((lim_mark u).pow 2).add (lim_var u)).sqrt

def score (s : ℝ) (p : Design) (w : Fin p.n → ℝ) :=
  maximum .upper (draw s p w).X

theorem score_eq (s : ℝ) (p : Design) (w : Fin p.n → ℝ) :
    score s p w = (s*p.marked + dot p.coef w) / (draw s p w).scale := by
  rw [score,scalar,draw_total];rfl

theorem linear_signed (m : Weight ν) (u t : ℝ) (hs : σ^2 = 1) :
    Tendsto (fun p => (sample ν p.n).real {w | σ * dot p.coef w ≤ t})
      (near u) (𝓝 (Φ t)) := by
  have abs : |σ| = 1 := by rw [←Real.sqrt_sq_eq_abs,hs,Real.sqrt_one]
  let a := fun (p : Design) (i : Fin p.n) => σ * p.coef i
  have v (p : Design) : varianceSum (a p) = p.var := by
    simp [varianceSum,var,a,mul_pow,hs]
  have d (p : Design) : thirdSum (a p) = thirdSum p.coef := by
    simp [thirdSum,a,abs_mul,abs]
  have e (p : Design) (w : Fin p.n → ℝ) : dot (a p) w = σ * dot p.coef w := by
    simp [dot,a,Finset.mul_sum,mul_assoc]
  have h := weighted_clt m a (by simp_rw [v];exact lim_var u)
    (by simp_rw [d];exact lim_third u) t
  simpa only [e] using h

theorem signed_draw (m : Weight ν) (s u t : ℝ) (hs : σ^2 = 1) :
    Tendsto (fun p => (sample ν p.n).real {w | σ * score s p w ≤ t})
      (near u) (𝓝 (Φ (t*√(1+(s*u)^2)-σ*(s*u)))) := by
  let L := chance (near u) (draws ν Design.n)
  have h : Tendsto (fun z => (draw s z.1 z.2).scale) L (𝓝 (√(1+(s*u)^2))) :=
    (scale_lim _).comp (drawn m u s)
  have r : Tendsto (fun z => z.1.marked) L (𝓝 u) :=
    (lim_mark u).comp (chance_fst _ _)
  refine moving (draws ν Design.n) (fun p w => σ * score s p w ≤ t)
    (fun p w => σ * dot p.coef w)
    (fun p w => t*(draw s p w).scale - σ*(s*p.marked)) Φ phi_cont.continuousAt
    (Eventually.of_forall fun y => linear_signed m u y hs)
    ((h.const_mul t).sub ((r.const_mul s).const_mul σ)) ?_
  filter_upwards [h.eventually (lt_mem_nhds (show 0 < √(1+(s*u)^2) by positivity))] with z hz
  rw [score_eq,←mul_div_assoc,div_le_iff₀ hz]
  constructor <;> intro h <;> linarith

theorem score_meas (s : ℝ) (p : Design) : Measurable (score s p) := by
  have mw : Measurable (fun w : Fin p.n → ℝ => weighted p.X w) := by
    unfold weighted;fun_prop
  exact (measurable_maximum .upper).comp (mw.comp
    ((setAt_meas p.i).comp (measurable_id.prodMk (measurable_const (a:=s)))))
end Design

end Wild45
