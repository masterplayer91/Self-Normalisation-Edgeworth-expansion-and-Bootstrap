import HD44.GJetAxes
import HD44.ObsPolyJoint
import HD44.RLevelNormalize
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Implicit
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction Counts.SparseRank Counts.SparseRank.Tilt
open Steps Counts.SparseRank.Tilt.Jet
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k d m l : ℕ}
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
variable {x : X} {v : V} {f : X × V → ℝ}
variable {B C A q s r a T η : ℝ}


/-- Absolute cost at a single order. A mark is additive in the word. -/
def slice (d : Jet.Frame ι X) (z : X) (l : ℕ) (b : Bool) (f : X → ℝ) :=
  ∑ u : Fin l → ι,(1 + ∑ j,d.fee b (u j)) *
    |jet (List.ofFn fun j => d.axis (u j)) f z|

theorem slice_succ (d : Jet.Frame ι X) (z : X) (l : ℕ) (b : Bool) (f : X → ℝ) :
    slice d z (l+1) b f =
    ∑ i, (slice d z l b (along (d.axis i) f) +
      d.fee b i * slice d z l false (along (d.axis i) f)) := by
  let e := Fin.consEquiv (n:=l) (fun _ => ι)
  rw [slice,←e.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [slice,slice,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [Fin.sum_univ_succ,List.ofFn_succ]
  cases b <;> simp [e,Fin.consEquiv,jet,Jet.Frame.fee]; ring

theorem cost_slices (d : Jet.Frame ι X) (z : X) (k : ℕ) (b : Bool) (f : X → ℝ) :
    d.cost z k b f = ∑ l ∈ Finset.range (k+1),slice d z l b f := by
  induction k generalizing f b with
  | zero => simp [Jet.Frame.cost,slice,jet]
  | succ k ih =>
    rw [Jet.Frame.cost,sum_range_succ']
    have hz : slice d z 0 b f = |f z| := by simp [slice,jet]
    rw [hz,add_comm _ (|f z|)]
    congr 1
    simp_rw [slice_succ]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [ih,ih,sum_add_distrib,←mul_sum]

theorem with_fee (d : Jet.Frame ι X) (z : X) (k : ℕ) (f : X → ℝ) (M : ℝ) :
    d.cost z k true f + M * d.cost z k false f =
      ∑ l ∈ Finset.range (k+1), ∑ u : Fin l → ι,
        (1+ (M + ∑ j,d.mark (u j))) * |jet (List.ofFn fun j => d.axis (u j)) f z| := by
  rw [cost_slices,cost_slices,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [slice,slice,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro u _
  simp [Jet.Frame.fee];ring

end HD44.Six.Osc.Cubic.Observed.Implicit
