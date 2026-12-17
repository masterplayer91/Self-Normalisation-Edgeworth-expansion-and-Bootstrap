import HD44.SBumpAffine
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


def term (D : Rows p p) (i j : Fin p) (left : Bool) : Full p → ℝ :=
  ⇑(row D i left) * ⇑(row D j left)

lemma normal_move (P : RowLaw p) (n : ℕ) (D : Rows p p) (i j : Fin p) :
    normal P n D true i j =
      normal P n D false i j + term D i j true + term D i j false := by
  funext u
  simp only [normal,numer,if_true,if_false,Bool.false_eq_true,moved,append,term,
    Pi.add_apply,Pi.mul_apply,row_left,row_right]
  ring

lemma term_price (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (qp : 0 < q)
    (x : Slot p → ℝ) (r : ℝ) (i j : Fin p) (left : Bool) :
    Priced (Limited n q) ((x,0),r) q bilinearPrice (term D i j left) :=
  bilinear qp (row D i left) (row D j left) (row_zero D i left x r) (row_zero D j left x r)
    (row_small nl qp i left) (row_small nl qp j left)

lemma term_zero (D : Rows p p) (x : Slot p → ℝ) (r : ℝ) (i j : Fin p) (left : Bool) :
    term D i j left ((x,0),r) = 0 := by simp only [term,Pi.mul_apply,row_zero,zero_mul]

def normalCost (T : ℝ) := 2*T + bilinearPrice + bilinearPrice

lemma normal_price (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (loc : Location n p q T) (diag : Bool) (r : ℝ) (i j : Fin p) :
    Priced (Limited n q) ((x₀,0),r) q (normalCost T) (normal P n D diag i j) := by
  have h := raw_price eq nl loc r i j
  cases diag
  · have u : 2*T ≤ normalCost T := by
      unfold normalCost bilinearPrice
      linarith
    refine ⟨h.nn.trans u,h.smooth,h.unit,?_⟩
    intro ws ne good len
    exact (h.coeff _ ne good len).trans (div_le_div_of_nonneg_right u (sq_nonneg q))
  · rw [normal_move]
    exact (h.add_term (term_price nl loc.sp x₀ r i j true) (term_zero ..)).add_term
      (term_price nl loc.sp x₀ r i j false) (term_zero ..)

lemma scale_fact (P : RowLaw p) (n : ℕ) (D : Rows p p) (r : ℝ) (i : Fin p) :
    (fun u => scale P n D r u i) =
    (fun u => (ratio p r u)⁻¹) * (fun u => (√(normal P n D true i i u))⁻¹) := by
  funext u
  have dn : 0 ≤ columnNorm D i := by rw [norm_gram]; positivity
  change r * columnNorm D i / (u.2 * √(moved P n u i i)) =
    (r⁻¹ * u.2)⁻¹ * (√(moved P n u i i / (columnNorm D i * columnNorm D i)))⁻¹
  rw [Real.sqrt_div' _ (mul_self_nonneg _),Real.sqrt_mul_self dn]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

def scaleCost (T : ℝ) :=
  let c := levelFloor T
  mix c (iteratePrice c 1 10) (iteratePrice c (iteratePrice c (normalCost T) 10) 10)

lemma scale_price (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (loc : Location n p q T) (qr : q ≤ r) (i : Fin p) :
    Priced (Limited n q) ((x₀,0),r) q (scaleCost T) (fun u => scale P n D r u i) := by
  have cp := level_pos loc.Ap
  have cq := location_lower loc
  have a := (ratio_price n x₀ loc.sp qr).inv (ratio_one x₀ (loc.sp.trans_le qr)) cp cq
  have b := (normal_price eq nl loc true r i i).sqrt (normal_one eq nl true r i) cp cq
  have d := b.inv (by simp only [normal_one eq nl true r i,Real.sqrt_one]) cp cq
  rw [scale_fact]
  exact a.mul d cp cq

end Bump

end HD44.Six.Osc.Cubic.Observed.Canon
