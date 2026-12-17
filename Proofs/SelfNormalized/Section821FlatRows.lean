import SelfNormalized.Section821Flat
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

open SelfNormalized.WildCube (Parameters Data)
variable {ν:ProbabilityMeasure ℝ} {B c t Q z β:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.Experiments (maximum_le_iff)
variable {r l:ℝ}

/-- Two inequalities, sharing a common correction. Each of the three
quantities in the comparison is a sum of functions of individual rows. -/
def linearTest (P:ProbabilityMeasure (Vec p)) (H:Table p) (a s:ℝ)
    (x:Rows n p) (j:Fin p):ℝ:=
  |(∑i,x i j)/√n|-s/2*(coordinateEmpiricalSquare j x-1)+a*contraction H (gramDiff P x)

theorem side_score [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) (H:Table p)
    (a s:ℝ) (x:Rows n p) (j:Fin p):
    adjusted n (s/(2*√n)) j (marks n H P a) x =
      (∑i,x i j)/√n-s/2*(coordinateEmpiricalSquare j x-1)+a*contraction H (gramDiff P x):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  rw [adjusted,shift_full]
  unfold tangentHalf tangentValue coordinateEmpiricalSquare
  rw [sum_sub_distrib,←Finset.mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,sub_div,mul_div_right_comm]
  rw [show s/(2*√n)/√n=s/2/n by rw [div_div,div_div,mul_assoc,←sq,sq_sqrt np.le]]
  field_simp
  <;> ring

theorem flat_formula [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) (H:Table p)
    (a s:ℝ) : flatSet n P H a s={x|∀j,linearTest P H a s x j≤s}:=by
  ext x
  change ((∀j,adjusted n (s/(2*√n)) j (marks n H P a) x≤s) ∧ (∀j,
    adjusted n (s/(2*√n)) j (marks n H (law (negs p) P) a) (rows (negs p) x)≤s)) ↔ _
  have q (j:Fin p):coordinateEmpiricalSquare j (rows (negs p) x)=coordinateEmpiricalSquare j x:=by
    simp [coordinateEmpiricalSquare,rows,negs,reflect,pm]
  have b (j:Fin p):(∑i,rows (negs p) x i j)/√n= -((∑i,x i j)/√n):=by
    simp [rows,negs,reflect,pm,Finset.sum_neg_distrib,neg_div]
  simp only [side_score,neg_diff,q,b,Set.mem_setOf_eq,linearTest]
  constructor
  · intro h j
    rcases le_total 0 ((∑i,x i j)/√n) with t|t
    · rw [abs_of_nonneg t];exact h.1 j
    · rw [abs_of_nonpos t];exact h.2 j
  · intro h
    constructor
    · intro j;linarith only [h j,le_abs_self ((∑i,x i j)/√n)]
    · intro j;linarith only [h j,neg_le_abs ((∑i,x i j)/√n)]

end OrdinaryWildThreeHalves.EvenFit.Moving
