import QuarticHybridContinuation
open MeasureTheory Set Finset Function
open scoped BigOperators ContDiff
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
open Experiments Specification
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
def sideInequality (s:Fin 3)(v w:ℝ):Prop:=if s=0 then True else if s=1 then v≤w else -v≤w
def cubePiece {p:ℕ}(u w:E→Fin p→ℝ)(s:Fin p→Fin 3):Set E:={x|∀i,sideInequality (s i) (u x i) (w x i)}
def positiveCube {p:ℕ}(u w:E→Fin p→ℝ):Set E:={x|∀i,|u x i|≤w x i}
def sideWeight {p:ℕ}(s:Fin p→Fin 3):ℝ:=∏i,if s i=0 then -1 else 1

theorem piece_measurable {p:ℕ}(u w:E→Fin p→ℝ)(um:Measurable u)(wm:Measurable w)(s:Fin p→Fin 3):
    MeasurableSet (cubePiece u w s):=by
  unfold cubePiece;rw [setOf_forall];apply MeasurableSet.iInter;intro i
  by_cases z:s i=0
  · simp [sideInequality,z]
  by_cases o:s i=1
  · simpa only [sideInequality,z,o,if_false,if_true] using measurableSet_le ((measurable_pi_apply i).comp um) ((measurable_pi_apply i).comp wm)
  · simpa only [sideInequality,z,o,if_false] using measurableSet_le (((measurable_pi_apply i).comp um).neg) ((measurable_pi_apply i).comp wm)

theorem positive_cube_measurable {p:ℕ}(u w:E→Fin p→ℝ)(um:Measurable u)(wm:Measurable w):MeasurableSet (positiveCube u w):=by
  unfold positiveCube;rw [setOf_forall];apply MeasurableSet.iInter;intro i
  exact measurableSet_le (((measurable_pi_apply i).comp um).abs) ((measurable_pi_apply i).comp wm)

private theorem product_pred {p:ℕ}(P:Fin p→Prop)[DecidablePred P]:
    (∏i,if P i then (1:ℝ) else 0)=if ∀i,P i then 1 else 0:=by
  classical
  split_ifs with all
  · simp [all]
  · push_neg at all;obtain ⟨i,ni⟩:=all
    exact Finset.prod_eq_zero (mem_univ i) (if_neg ni)

/-- The product formula uses exclusively closed inequalities. In particular it
remains exact at atoms of the empirical or population distribution. -/
theorem closed_cube_indicator_expansion {p:ℕ}(u w:E→Fin p→ℝ)(wp:∀x j,0≤w x j)(x:E):
    (positiveCube u w).indicator (fun _=>(1:ℝ)) x=
      ∑s:Fin p→Fin 3,sideWeight s*(cubePiece u w s).indicator (fun _=>(1:ℝ)) x:=by
  classical
  let W:=fun s:Fin 3=>if s=0 then (-1:ℝ) else 1
  let I:=fun (i:Fin p)(s:Fin 3)=>if sideInequality s (u x i) (w x i) then (1:ℝ) else 0
  have each(i): (if |u x i|≤w x i then (1:ℝ) else 0)=∑s:Fin 3,W s*I i s:=by
    simp only [Fin.sum_univ_three,W,I,sideInequality];simp
    by_cases a:u x i≤w x i <;> by_cases b:-u x i≤w x i
    · simp [abs_le.mpr ⟨by linarith only [b],a⟩,a,b]
    · simp [show ¬|u x i|≤w x i from fun h=>b (by linarith only [(abs_le.mp h).1]),a,b]
    · simp [show ¬|u x i|≤w x i from fun h=>a (abs_le.mp h).2,a,b]
    · linarith only [wp x i,lt_of_not_ge a,lt_of_not_ge b]
  have factor(s:Fin p→Fin 3): (∏i,W (s i)*I i (s i))=
      sideWeight s*(cubePiece u w s).indicator (fun _=>(1:ℝ)) x:=by
    rw [prod_mul_distrib];congr 1
    unfold I;rw [product_pred];simp only [Set.indicator_apply,cubePiece,Set.mem_setOf_eq]
  conv_lhs=>simp only [Set.indicator_apply,positiveCube,Set.mem_setOf_eq]
  rw [←product_pred,show (∏i,if |u x i|≤w x i then (1:ℝ) else 0)=∏i,∑s:Fin 3,W s*I i s by simp_rw [each]]
  simpa only [Finset.prod_univ_sum,Fintype.piFinset_univ,factor]
end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.closed_cube_indicator_expansion
