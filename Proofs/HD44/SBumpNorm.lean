import HD44.SBumpQuadratic
import HD44.TrialPolyFloor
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
variable {m n p k : ℕ} [NeZero n] [NeZero p] {D : Rows m p}
variable {q c T U V r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {z : E} {vs : List E} {P : E → Prop}

namespace SBump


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


lemma gram_pos (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (i : Fin p) :
    0 < gram D i i := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact lt_of_lt_of_le (by positivity) (nl i)

lemma norm_pos (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (i : Fin p) :
    0 < columnNorm D i := by
  rw [norm_gram]
  exact Real.sqrt_pos.mpr (gram_pos nl i)

lemma norm_cap (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (i : Fin p) :
    √(n:ℝ) ≤ 2*columnNorm D i := by
  have c := norm_pos nl i
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow,norm_gram,Real.sq_sqrt (gram_pos nl i).le]
  linarith only [nl i,gram_pos nl i]

lemma row_bound (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (qp : 0 < q) (i : Fin p)
    {x : ℝ} (b : |x| ≤ √(n:ℝ)/q*2) : |x / columnNorm D i| ≤ 4/q := by
  have c := norm_pos nl i
  rw [abs_div,abs_of_pos c,div_le_iff₀ c]
  refine b.trans ?_
  have e := div_le_div_of_nonneg_right (norm_cap nl i) qp.le
  exact (mul_le_mul_of_nonneg_right e (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma scatter_bound (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (loc : Location n p q T)
    (i j : Fin p) {x y : ℝ} (bx : |x| ≤ 1) (by' : |y| ≤ 1) :
    |(x+y)/(2*mu n p ^ 2)/(columnNorm D i * columnNorm D j)| ≤ 2*T/q^2 := by
  have qp := loc.sp
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have mp : 0 < mu n p := mu_pos
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [abs_div,abs_div,abs_of_pos (norm_prod_pos nl i j),
    abs_of_pos (by positivity : 0 < 2*mu n p ^ 2)]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (n:ℝ)/2)
    (norm_prod_lower nl i j)).trans ?_
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add bx by')) (by positivity)) (by positivity)).trans ?_
  rw [show (1+1:ℝ)/(2*mu n p ^ 2)/((n:ℝ)/2) = 2/Dsize n p by rw [←mu_sq];field_simp;ring]
  exact (div_le_div_iff₀ dp (by positivity)).mpr (by linarith only [loc.up])

end SBump

end HD44.Six.Counts.SparseRank.TrialPoly
