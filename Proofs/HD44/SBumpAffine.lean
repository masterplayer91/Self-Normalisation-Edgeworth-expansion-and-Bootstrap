import HD44.SBumpAxis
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


def normal (P : RowLaw p) (n : ℕ) (D : Rows p p) (diag : Bool) (i j : Fin p)
    (u : Full p) := numer P n diag u i j / (columnNorm D i * columnNorm D j)

def slope (n : ℕ) (D : Rows p p) (i j : Fin p) : Full p →L[ℝ] ℝ :=
  let a : (Slot p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Slot.cov i j)
  let b : (Slot p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Slot.cov j i)
  let base := (ContinuousLinearMap.fst ℝ (Slot p → ℝ) (Params p)).comp
    (ContinuousLinearMap.fst ℝ (Input p) ℝ)
  ((2 * mu n p ^ 2)⁻¹ / (columnNorm D i * columnNorm D j)) • (a+b).comp base

lemma slope_apply (n : ℕ) (D : Rows p p) (i j : Fin p) (u : Full p) :
    slope n D i j u = (u.1.1 (.cov i j)+u.1.1 (.cov j i))/(2*mu n p ^ 2)/
      (columnNorm D i*columnNorm D j) := by
  change ((2*mu n p ^ 2)⁻¹/(columnNorm D i*columnNorm D j)) *
    (u.1.1 (.cov i j)+u.1.1 (.cov j i)) = _
  ring

lemma slope_abs (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (loc : Location n p q T) (i j : Fin p) :
    ∀ a, Limited n q a → |slope n D i j a| ≤ 2*T/q^2 := by
  intro a ha
  rw [slope_apply]
  exact scatter_bound nl loc i j (ha.1 _) (ha.1 _)

lemma normal_zero (eq : scatter P n x₀ = gram D) (diag : Bool) (r : ℝ) (i j : Fin p) :
    normal P n D diag i j ((x₀,0),r) = gram D i j / (columnNorm D i * columnNorm D j) := by
  cases diag <;> simp [normal,numer,moved,raw,append,eq]

lemma normal_one (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (diag : Bool) (r : ℝ) (i : Fin p) :
    normal P n D diag i i ((x₀,0),r) = 1 := by
  have dp := gram_pos nl i
  rw [normal_zero eq,norm_gram,Real.mul_self_sqrt dp.le,div_self dp.ne']

lemma normal_affine (P : RowLaw p) (n : ℕ) (D : Rows p p) (i j : Fin p) :
    normal P n D false i j =
      (fun _ => normal P n D false i j 0) + ⇑(slope n D i j) := by
  funext u
  rw [Pi.add_apply,slope_apply]
  simp only [normal,numer,Bool.false_eq_true,if_false,raw,Observed.scatter,
    addCenter,Prod.fst_zero,Pi.zero_apply]
  ring

lemma raw_price (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (loc : Location n p q T) (r : ℝ) (i j : Fin p) :
    Priced (Limited n q) ((x₀,0),r) q (2*T) (normal P n D false i j) := by
  have tp := zero_lt_one.trans_le loc.Ap
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [normal_affine]
    exact contDiffAt_const.add (slope n D i j).contDiff.contDiffAt
  · have h := norm_prod_pos nl i j
    rw [normal_zero eq,abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
    exact gram_abs nl i j
  · intro ws ne good _
    rw [normal_affine,Level.add (g:=⇑(slope n D i j)) contDiffAt_const
      (slope n D i j).contDiff.contDiffAt,Level.const ne,zero_add]
    exact Level.linear (slope n D i j) (by positivity) ne good (slope_abs nl loc i j)

end Bump

end HD44.Six.Osc.Cubic.Observed.Canon
