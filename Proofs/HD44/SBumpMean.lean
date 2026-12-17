import HD44.SBumpScale
import HD44.RLevelAxes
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


variable {d : ℕ} {L : Fin d → Fin p → Params p}

lemma vector_limited (n : ℕ) (qp : 0 < q) (size : LaneSize L) (v : Axis p d) :
    Limited n q (vector n q L v) := by
  have sn : 0 ≤ √(n:ℝ)/q := by positivity
  have nn : 0 ≤ √(n:ℝ)/q*2 := by positivity
  have ip : 0 ≤ 1/q := by positivity
  rcases v with _ | (s|⟨i,j⟩)
  · simp [Limited,vector,abs_of_pos (inv_pos.mpr qp),one_div,nn]
  · simp [Limited,vector,basisVec,nn,qp.le]
    intro l
    split <;> norm_num
  · simp only [Limited,vector,Pi.zero_apply,abs_zero,zero_le_one,implies_true,
      Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg sn,ip,
      true_and,and_true]
    intro k
    exact ⟨mul_le_mul_of_nonneg_left (size i j k).1 sn,
      mul_le_mul_of_nonneg_left (size i j k).2 sn⟩

lemma directions_limited (n : ℕ) (qp : 0 < q) (size : LaneSize L) (vs : List (Axis p d)) :
    ∀ a ∈ vs.map (vector n q L), Limited n q a := by
  intro a ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  exact vector_limited n qp size v

def linearMean (D : Rows p p) (q : ℝ) (diag : Bool) (i : Fin p) : Full p →L[ℝ] ℝ :=
  if diag then 0 else q • (row D i true + row D i false)

lemma linear_zero (D : Rows p p) (q r : ℝ) (diag : Bool) (i : Fin p) (x : Slot p → ℝ) :
    linearMean D q diag i ((x,0),r) = 0 := by
  cases diag <;> simp [linearMean,row_zero]

lemma linear_small (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (qp : 0 < q)
    (diag : Bool) (i : Fin p) : ∀ a, Limited n q a → |linearMean D q diag i a| ≤ 8 := by
  intro a ha
  cases diag
  · change |q * (row D i true a + row D i false a)| ≤ 8
    rw [abs_mul,abs_of_pos qp]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
      (row_small nl qp i true a ha) (row_small nl qp i false a ha))) qp.le).trans_eq ?_
    field_simp
    ring
  · simp [linearMean]

lemma mean_fact (P : RowLaw p) (n : ℕ) (D : Rows p p) (r q : ℝ)
    (diag : Bool) (i : Fin p) : (fun u => mentry P n D r q diag u i) =
      (fun u => scale P n D r u i) * ⇑(linearMean D q diag i) := by
  funext u
  cases diag <;> simp [mentry,center,linearMean,row_left,row_right]
  ring

lemma mean_price (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (loc : Location n p q T) (qr : q ≤ r) (diag : Bool)
    (vs : List (Full p)) (good : ∀ a ∈ vs, Limited n q a) (len : vs.length ≤ 10) (i : Fin p) :
    |jet vs (fun u => mentry P n D r q diag u i) ((x₀,0),r)| ≤
      meanPrice (levelFloor T) (scaleCost T) := by
  rw [mean_fact]
  exact (scale_price eq nl loc qr i).mean (level_pos loc.Ap) (location_lower loc)
    (linearMean D q diag i) (linear_zero ..) (linear_small nl loc.sp diag i) good len

end Bump

end HD44.Six.Osc.Cubic.Observed.Canon
