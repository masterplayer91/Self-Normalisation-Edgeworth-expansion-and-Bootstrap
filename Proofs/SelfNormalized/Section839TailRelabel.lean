import SelfNormalized.Section839TailThreshold
import SelfNormalized.Section839TailScalar
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open WildCountSupport.Specification (correl)
variable {k m n p : ℕ}
variable {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K η s g C H c d a b r R t : ℝ}
set_option maxHeartbeats 2100000

/-- Relabel the surviving rows as an ordinary iid sample. The law and
the squared-score event are both transported by the same bijection. -/
theorem residualTail_eq {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α) (n:ℕ)
    (X:α→ℝ) (I:Finset (Fin n)) (v:ℝ): residualTail P X I v =
    (sample P (n-I.card)).real {x|v≤(partialSN univ (fun i=>X (x i)))^2}:=by
  classical
  let e:{i:Fin n // i∉I} ≃ Fin (n-I.card):=Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe])
  let E:=MeasurableEquiv.piCongrLeft (fun _:Fin (n-I.card)=>α) e
  let μ:=Measure.pi fun _:{i:Fin n // i∉I}=>(P:Measure α)
  have mp:MeasurePreserving E μ (sample P (n-I.card)):= measurePreserving_piCongrLeft (fun _:Fin (n-I.card)=>(P:Measure α)) e
  have corr(x:{i:Fin n // i∉I}→α)(f:α→ℝ): (∑j,f ((E x) j))=∑i,f (x i):=by
    rw [←e.sum_comp (fun j=>f ((E x) j))];simp only [E,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  have eq:E ⁻¹' {x|v≤(partialSN univ (fun i=>X (x i)))^2}={x|v≤(partialSN univ (fun i=>X (x i)))^2}:=by
    ext x;change (v≤(partialSN univ (fun i=>X ((E x) i)))^2)↔_
    unfold partialSN;rw [corr x X,corr x (fun y=>X y^2)];rfl
  unfold Measure.real;rw [←mp.map_eq,MeasurableEquiv.map_apply,eq];rfl



theorem deleted_price (law:dataClass P M κ U) (hn:2≤n) (hs:3≤s) (i:Fin n) (j:Fin p) :
    residualTail P (fun x=>x j) {i} ((s-margin p s)^2-1) ≤
      scalarTailPrice M (n-1) (deletionCut p s):= by
  letI : NeZero (n-1) := ⟨by omega⟩
  rw [residualTail_eq,card_singleton,←deletion_sq hs p]
  have ii:Integrable (fun x=>x j^2) (P:Measure (Vec p)):=by
    by_contra e
    have v:=(law.1 j).2.1
    rw [integral_undef e] at v
    norm_num at v
  exact squared_self_normalized_tail P (n-1) (fun x=>x j) (measurable_pi_apply j)
    (law.1 j).2.2.1 ii (law.1 j).1 (law.1 j).2.1 (law.1 j).2.2.2 (sqrt_nonneg _)
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
