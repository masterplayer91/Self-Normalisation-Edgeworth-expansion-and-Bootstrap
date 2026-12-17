import HD44.RBlockBumpInv
import HD44.RBlockDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Tilt.Jet
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y D : Rows n p}
variable {q c T U V r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {z : E} {vs : List E} {P : E → Prop}
variable {x₀ : Arr p}

namespace Block

def axis (n p : ℕ) [NeZero n] (q : ℝ) : Spec p → Prop :=
  fun a => a ∈ Set.range (stretched n p q)

def normalGram (Y D : Rows n p) (x₀ : Arr p) (i j : Fin p) (u : Spec p) :=
  localGram Y x₀ u i j / (columnNorm D i * columnNorm D j)

def slope (D : Rows n p) (i j : Fin p) : Spec p →L[ℝ] ℝ :=
  let a : Arr p →L[ℝ] ℝ := ContinuousLinearMap.proj (i,j)
  let b : Arr p →L[ℝ] ℝ := ContinuousLinearMap.proj (j,i)
  (17 / mu n p ^ 2 / (columnNorm D i * columnNorm D j)) •
    (a+b).comp (ContinuousLinearMap.fst ℝ (Arr p) ℝ)

lemma norm_prod_lower (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (i j : Fin p) :
    (n:ℝ)/2 ≤ columnNorm D i * columnNorm D j := by
  have nn : 0 ≤ (n:ℝ)/2 := by positivity
  rw [norm_gram,norm_gram]
  calc
    _ = √((n:ℝ)/2) * √((n:ℝ)/2) := (Real.mul_self_sqrt nn).symm
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (nl i)) (Real.sqrt_le_sqrt (nl j))
      (sqrt_nonneg _) (sqrt_nonneg _)

lemma norm_prod_pos (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (i j : Fin p) :
    0 < columnNorm D i * columnNorm D j := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact lt_of_lt_of_le (by positivity) (norm_prod_lower nl i j)

lemma gram_abs (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (i j : Fin p) :
    |gram D i j| ≤ columnNorm D i * columnNorm D j := by
  have nn : 0 ≤ gram D i i := le_trans (by positivity) (nl i)
  have h : gram D i j ^ 2 ≤ gram D i i * gram D j j := by
    simpa only [gram,sq] using sum_mul_sq_le_sq_mul_sq univ (fun a => D a i) (fun a => D a j)
  rw [norm_gram,norm_gram,←Real.sqrt_mul nn,←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

lemma slope_abs (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (qp : 0 < q) (i j : Fin p) :
    ∀ a, axis n p q a → |slope D i j a| ≤ 68/q^2 := by
  rintro a ⟨v,rfl⟩
  have mp : 0 < mu n p := mu_pos
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ep := norm_prod_pos nl i j
  cases v with
  | none =>
    change |(17/mu n p ^ 2/(columnNorm D i*columnNorm D j)) * (0+0)| ≤ _
    simp
    positivity
  | some v =>
    change |(17/mu n p ^ 2/(columnNorm D i*columnNorm D j)) *
      (Dsize n p/q^2*basisVec v (i,j)+Dsize n p/q^2*basisVec v (j,i))| ≤ _
    have b (w : Coord p) : |Dsize n p/q^2*basisVec v w| ≤ Dsize n p/q^2 := by
      have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
      unfold basisVec
      split
      · rw [mul_one,abs_of_pos (by positivity)]
      · rw [mul_zero,abs_zero]; positivity
    rw [abs_mul,abs_of_pos (by positivity : 0 < 17/mu n p ^ 2/(columnNorm D i*columnNorm D j))]
    refine (mul_le_mul (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < (n:ℝ)/2) (norm_prod_lower nl i j))
      ((abs_add_le _ _).trans (add_le_add (b _) (b _))) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [←mu_sq]
    field_simp
    ring

end Block

end HD44.Six.Counts.SparseRank.TrialPoly
