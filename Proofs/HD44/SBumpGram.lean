import HD44.SBumpSmooth
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet
open HD44.Six.Counts.SparseRank.TrialPoly (basisVec covar)
open TrialPoly.SBump
open TrialPoly (levelFloor level_pos location_lower)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m : ℕ} [NeZero n] [NeZero p]
variable {q T r c : ℝ} {P : RowLaw p} {D : Rows p p} {x₀ : Slot p → ℝ}

namespace Bump


def scaled (P : RowLaw p) (n : ℕ) (D : Rows p p) (r : ℝ) (diag : Bool) (i j : Fin p) :=
  normal P n D diag i j * ((fun u => scale P n D r u i) * (fun u => scale P n D r u j))

def gramCost (T : ℝ) :=
  mix (levelFloor T) (normalCost T) (mix (levelFloor T) (scaleCost T) (scaleCost T))

lemma scaled_price (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (loc : Location n p q T) (qr : q ≤ r) (diag : Bool) (i j : Fin p) :
    Priced (Limited n q) ((x₀,0),r) q (gramCost T) (scaled P n D r diag i j) := by
  have cp := level_pos loc.Ap
  have cq := location_lower loc
  have st := scale_price eq nl loc qr
  exact (normal_price eq nl loc diag r i j).mul ((st i).mul (st j) cp cq) cp cq

lemma gram_fact (P : RowLaw p) (n : ℕ) (D : Rows p p) (r q : ℝ)
    (diag : Bool) (i j : Fin p) : (fun u => Hentry P n D r q diag u i j) =
      fun u => q^2 * ((scaled P n D r diag i j +
        (fun _ : Full p => -(gram D i j / (columnNorm D i * columnNorm D j)))) u) := by
  funext u
  simp only [scaled,normal,Hentry,bump,Pi.add_apply,Pi.mul_apply]
  ring

lemma gram_price (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (loc : Location n p q T) (qr : q ≤ r) (diag : Bool)
    (vs : List (Full p)) (good : ∀ a ∈ vs, Limited n q a) (len : vs.length ≤ 10) (i j : Fin p) :
    |jet vs (fun u => Hentry P n D r q diag u i j) ((x₀,0),r)| ≤ |gramCost T| := by
  have qp := loc.sp
  have rp := qp.trans_le qr
  by_cases ne : vs = []
  · rw [ne,jet]
    simp only [Hentry_zero eq nl rp,Pi.zero_apply,abs_zero]
    exact abs_nonneg _
  have h := scaled_price eq nl loc qr diag i j
  have jh := h.coeff vs ne good len
  let d : Full p → ℝ := fun _ => -(gram D i j / (columnNorm D i * columnNorm D j))
  have ds : ContDiffAt ℝ ∞ d ((x₀,0),r) := contDiffAt_const
  rw [gram_fact,Level.times_const (f:=scaled P n D r diag i j + d)
    (h.smooth.add ds),Level.add h.smooth ds]
  unfold d
  rw [Level.const ne,add_zero,abs_mul,abs_of_pos (sq_pos_of_pos qp)]
  refine (mul_le_mul_of_nonneg_left jh (sq_nonneg q)).trans ?_
  rw [mul_div_cancel₀ _ (sq_pos_of_pos qp).ne']
  exact le_abs_self _

end Bump

end HD44.Six.Osc.Cubic.Observed.Canon
