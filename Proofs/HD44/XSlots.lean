import HD44.XPolynomial
import HD44.XHSlot
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Osc.Cubic.Observed
open Uniform.Cubic (On selectSigns select_abs signDir extendI len pair)
open TrialPoly (Coord Arr entryD innerBall ball_meas)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {n p m k l : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C H G B Z E J : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {X : Rows n p} {s θ d z : Vec p} {x v : I → ℝ}
variable {ι : Type} [Fintype ι]

open TrialPoly (covar)
variable {α : Fin p → ℂ} {β : Slot p → ℂ} {j' : ι → Slot p} {w : ι → ℂ}


def tag (P : RowLaw p) (n : ℕ) (d : ℕ) (s : Slot p) (x : Vec p) : ℂ :=
  if degree s = d then (centeredSlot P n s x:ℂ) else 0

def rowU (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) (s : Slot p) :=
  thirdOne n (P:Measure (Vec p)) (raw n α) (tag P n 3 s)
def rowV (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) (s t : Slot p) :=
  thirdTwo n (P:Measure (Vec p)) (raw n α) (tag P n 2 s) (tag P n 3 t)

theorem collect_eval (j : ι → Slot p) (w : ι → ℂ) (f : Slot p → ℂ) :
    (∑ s, High.collect j w s * f s) = ∑ i,w i*f (j i) := by
  simp only [High.collect,sum_mul,ite_mul,zero_mul]
  rw [sum_comm];simp

theorem mark_blend (P : RowLaw p) (n d : ℕ) (j : ι → Slot p) (w : ι → ℂ) :
    mark P n (High.collect j w) d = blend w (fun i => tag P n d (j i)) := by
  funext x
  rw [mark,←show (∑ s, High.collect j w s * tag P n d s x) =
      (∑ s, if degree s = d then High.collect j w s * (centeredSlot P n s x:ℂ) else 0) by
        simp only [tag,mul_ite,mul_zero]]
  exact collect_eval _ _ _

theorem raw_blend (n : ℕ) (j : ι → Slot p) (w : ι → ℂ) :
    rawMark n (High.collect j w) 2 = blend w (fun i => pureY n (j i)) := by
  funext x
  unfold blend
  rw [←collect_eval j w (fun s => pureY n s x)]
  apply sum_congr rfl
  intro s _
  cases s <;> simp [pureY,isCov,degree]

theorem sigma_blend (P : RowLaw p) (n : ℕ) (j : ι → Slot p) (w : ι → ℂ) :
    markSigma P n (High.collect j w) = ∑ i,w i*pureSigma P n (j i) := by
  rw [←collect_eval j w (pureSigma P n),←Equiv.sum_comp (encode (p:=p)).symm]
  simp only [SlotCode,Fintype.sum_sum_type,encode,Equiv.coe_fn_symm_mk,pureSigma,mul_zero,
    sum_const_zero,add_zero,markSigma,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold covar
  ring

theorem model_blend (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) (j : ι → Slot p) (w : ι → ℂ) :
    modified n (P:Measure (Vec p)) (raw n α) (rawMark n (High.collect j w) 2)
      (quadSigma P n α) (markSigma P n (High.collect j w)) =
    qMark univ (row0 P n α) (fun i => row1 P n α (j i))
      (fun i l => row2 P n α (j i) (j l)) w := by
  rw [raw_blend,sigma_blend]
  exact blend_formula _ _ _ _ _ _ (fun i => pureSigma P n (j i))

theorem odd_blend (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) (j : ι → Slot p) (w : ι → ℂ) :
    thirdForm n (P:Measure (Vec p)) (raw n α) (mark P n (High.collect j w) 2)
      (mark P n (High.collect j w) 3) =
    qMark univ 0 (fun i => rowU P n α (j i)) (fun i l => rowV P n α (j i) (j l)) w := by
  rw [mark_blend,mark_blend]
  exact third_formula _ _ _ _ _ _

theorem row1_zero {s : Slot p} (h : ¬isCov s) : row1 P n α s = 0 := by
  cases s <;> simp_all [row1,modelOne,pureY,pureSigma,isCov,expect_const]
theorem row2_zero {s l : Slot p} (h : ¬(isCov s ∧ isCov l)) : row2 P n α s l = 0 := by
  cases s <;> cases l <;> simp_all [row2,modelTwo,pureY,pureSigma,isCov,expect_const]
theorem rowU_zero {s : Slot p} (h : ¬isThird s) : rowU P n α s = 0 := by
  cases s <;> simp_all [rowU,thirdOne,tag,isThird,degree,expect_const]
theorem rowV_zero {s l : Slot p} (h : ¬(isCov s ∧ isThird l)) : rowV P n α s l = 0 := by
  cases s <;> cases l <;> simp_all [rowV,thirdTwo,tag,isThird,isCov,degree,expect_const]

end HD44.Six.Counts.SparseRank.Pop
