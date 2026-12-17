import HD44.RBlockRescaleGram
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Steps
open Winner (dot freq)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] [NeZero n] {I : Finset (Fin p)} {b M κ : ℝ}
variable {D : Rows p p} {P : RowLaw p}

theorem rescale_pos (p n : ℕ) [NeZero p] [NeZero n] : 0 < √((p:ℝ)/(n:ℝ)) := by
  exact Real.sqrt_pos.mpr (div_pos (by exact_mod_cast NeZero.pos p) (by exact_mod_cast NeZero.pos n))

theorem rescaled_safe (n : ℕ) [NeZero n] (sd : safe D) : safe (rescaled n D) := by
  intro i
  have h : 0 < √((p:ℝ)/(n:ℝ)) := rescale_pos p n
  rw [rescaled,scaled_norm h]
  exact mul_ne_zero h.ne' (sd i)

theorem rescaled_hits (n : ℕ) [NeZero n] (D : Rows p p) (r : ℝ) (I : Finset (Fin p)) :
    hits (rescaled n D) r I = hits D r I := by
  rw [rescaled,hits_scale (rescale_pos p n)]

theorem rescaled_lower (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) :
    ∀ i,(p:ℝ)/2 ≤ gram (rescaled n D) i i := by
  intro i
  rw [rescaled_gram]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (nl i) (by positivity : 0 ≤ (p:ℝ)/(n:ℝ)))
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  field_simp

theorem scaled_col (a : ℝ) (D : Rows p p) (j : Fin p) (x : Vec p) :
    Tilt.col (a • D) j x = a * Tilt.col D j x := by
  simp only [Tilt.col,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl (fun k _ => by ring)

def rescaled_lift (n : ℕ) [NeZero n] (L : Tilt.Lift D I) :
    Tilt.Lift (rescaled n D) I where
  map x := L.map ((√((p:ℝ)/(n:ℝ)))⁻¹ • x)
  zero := by simp [L.zero]
  smooth := L.smooth.comp (contDiff_const.smul contDiff_id)
  right := by
    intro x j hj
    have h : 0 < √((p:ℝ)/(n:ℝ)) := rescale_pos p n
    rw [rescaled,scaled_col,L.right _ j hj,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ h.ne']

def rescaled_controlled (n : ℕ) [NeZero n] (L : Tilt.Jet.Controlled D I b) :
    Tilt.Jet.Controlled (rescaled n D) I b where
  map := L.map.comp ((√((p:ℝ)/(n:ℝ)))⁻¹ • ContinuousLinearMap.id ℝ (Vec p))
  right := (rescaled_lift n L.lift).right
  bound := by
    intro x
    have h : 0 < √((p:ℝ)/(n:ℝ)) := rescale_pos p n
    refine (L.bound ((√((p:ℝ)/(n:ℝ)))⁻¹ • x)).trans_eq ?_
    congr 1
    refine sum_congr rfl (fun j _ => ?_)
    rw [rescaled,scaled_norm h,Pi.smul_apply,smul_eq_mul]
    simp only [div_eq_mul_inv,mul_inv]
    ring

open Osc.Cubic.Observed

theorem chart_lower {m : ℕ} {Y : Rows m p} (std : standardRows P) (r : Regime n p M κ)
    (cl : withinChart P n M (gram Y)) : ∀ i, (n:ℝ)/2 ≤ gram Y i i := by
  intro i
  have b := ((le_mul_of_one_le_left (abs_nonneg _) size_lb).trans (cl i i)).trans r.cap
  rw [(std i).2,abs_le] at b
  have h : 1/2 ≤ gram Y i i / n := by linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  linarith [(le_div_iff₀ np).mp h]

end HD44.Six.Counts.SparseRank.TrialPoly
