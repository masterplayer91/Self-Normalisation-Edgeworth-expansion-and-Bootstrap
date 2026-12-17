import PrimitiveRankJump
open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal Classical Function
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open TrueBoundedComponent
variable {E:Type*}[MeasurableSpace E]
/-- Explicit conditional row law, including an arbitrary probability fallback
on a null mark. The mark's weight is then zero throughout the decomposition. -/
def conditional (μ:Measure E)[IsProbabilityMeasure μ](S:Set E):Measure E:=
  if μ S=0 then μ else (μ S)⁻¹ • μ.restrict S
instance conditional_prob (μ:Measure E)[IsProbabilityMeasure μ](S:Set E):IsProbabilityMeasure (conditional μ S):=by
  unfold conditional;split
  · infer_instance
  · rename_i nz;constructor
    simp [Measure.smul_apply,Measure.restrict_apply,smul_eq_mul,ENNReal.inv_mul_cancel nz (measure_ne_top μ _)]
theorem weight_cond (μ:Measure E)[IsProbabilityMeasure μ](S:Set E):
    (μ S) • conditional μ S=μ.restrict S:=by
  unfold conditional;split
  · rename_i z;rw [z,zero_smul,Measure.restrict_eq_zero.mpr z]
  · rename_i nz;rw [smul_smul,ENNReal.mul_inv_cancel nz (measure_ne_top _ _),one_smul]

def partition {I:Type*}[Fintype I](S:I→Set E)(mask:I→Bool):Set (I→E):=
  Set.univ.pi (fun i=>if mask i then S i else (S i)ᶜ)

theorem partition_m {I:Type*}[Fintype I](S:I→Set E)(m:∀i,MeasurableSet (S i))(mask:I→Bool):
    MeasurableSet (partition S mask):=by
  apply MeasurableSet.univ_pi;intro i;split <;> first |exact m i|exact (m i).compl

def weight {I:Type*}[Fintype I](μ:I→Measure E)(S:I→Set E)(mask:I→Bool):ℝ≥0∞:=
  ∏i,μ i (if mask i then S i else (S i)ᶜ)

def conditioned {I:Type*}[Fintype I](μ:I→Measure E)[∀i,IsProbabilityMeasure (μ i)](S:I→Set E)(mask:I→Bool):Measure (I→E):=
  Measure.pi (fun i=>conditional (μ i) (if mask i then S i else (S i)ᶜ))

/-- Under independent nonidentical rows, fixing their complete mark vector
leaves an exact product law of the individually restricted rows. -/
theorem freeze_exact {I:Type*}[Fintype I](μ:I→Measure E)[∀i,IsProbabilityMeasure (μ i)]
    (S:I→Set E)(mask:I→Bool):
    (Measure.pi μ).restrict (partition S mask)=weight μ S mask • conditioned μ S mask:=by
  let T:=fun i=>if mask i then S i else (S i)ᶜ
  change (Measure.pi μ).restrict (Set.univ.pi T)=_ • Measure.pi _
  rw [Measure.restrict_pi_pi]
  apply (Measure.pi_eq fun A hm=>?_)
  rw [Measure.smul_apply,Measure.pi_pi]
  simp only [weight,smul_eq_mul,←prod_mul_distrib]
  apply prod_congr rfl;intro i _
  change (μ i (T i) • conditional (μ i) (T i)) (A i)=_
  rw [weight_cond]

theorem partition_disjoint {I:Type*}[Fintype I](S:I→Set E):
    Pairwise (Disjoint on partition S):=by
  intro m m' dif
  apply Set.disjoint_left.mpr
  intro x h₁ h₂
  apply dif;funext i
  have a:=h₁ i (Set.mem_univ i)
  have b:=h₂ i (Set.mem_univ i)
  cases e:m i <;>cases f:m' i <;>simp_all

theorem partition_all {I:Type*}[Fintype I](S:I→Set E):⋃m:I→Bool,partition S m=Set.univ:=by
  ext x;simp only [mem_iUnion,Set.mem_univ,iff_true]
  refine ⟨fun i=>decide (x i∈S i),fun i _=>?_⟩
  by_cases q:x i∈S i <;>simp [q]

/-- Exact mixture identity on any measurable event E0, with all labels
weighted under the actual parent; there is no independent calibration fold. -/
theorem marked_probability {I:Type*}[Fintype I](μ:I→Measure E)[∀i,IsProbabilityMeasure (μ i)]
    (S:I→Set E)(m:∀i,MeasurableSet (S i))(E0:Set (I→E))(mE:MeasurableSet E0):
    Measure.pi μ E0=∑mask:I→Bool,weight μ S mask * conditioned μ S mask E0:=by
  let A:=fun mask=>E0∩partition S mask
  have ds:Pairwise (Disjoint on A):=fun i j h=>(partition_disjoint S h).mono inter_subset_right inter_subset_right
  have all:(⋃mask:I→Bool,A mask)=E0:=by rw [show (⋃mask:I→Bool,A mask)=E0∩(⋃mask:I→Bool,partition S mask) by rw [Set.inter_iUnion],partition_all,Set.inter_univ]
  conv_lhs=>rw [←all,measure_iUnion ds (fun i=>mE.inter (partition_m S m i)),tsum_fintype]
  apply sum_congr rfl;intro mask _
  change Measure.pi μ (E0∩partition S mask)=_
  rw [←Measure.restrict_apply mE,freeze_exact,Measure.smul_apply,smul_eq_mul]

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.marked_probability
