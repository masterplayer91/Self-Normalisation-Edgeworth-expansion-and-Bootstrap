import FullMixtureLaw
import ActualMultipleMarks
namespace SelfNormalized.CountedSampling
open MeasureTheory Finset
open scoped ENNReal NNReal
noncomputable section

def coordinate {n:ℕ} (S:Finset (Fin n)) (μ ν:Measure ℝ) (i:Fin n) := if i∈S then ν else μ
instance {n:ℕ} (S:Finset (Fin n)) (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i:Fin n):
    IsProbabilityMeasure (coordinate S μ ν i) := by unfold coordinate;split <;> infer_instance

def weight (u v:ℝ≥0) (n k:ℕ):ℝ≥0∞ := (v:ℝ≥0∞)^k*(u:ℝ≥0∞)^(n-k)

theorem masks (n:ℕ) (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (u v:ℝ≥0) :
    Measure.pi (fun _:Fin n=>(v:ℝ≥0∞) • ν+(u:ℝ≥0∞) • μ)=
    ∑ S:Finset (Fin n), weight u v n S.card • Measure.pi (coordinate S μ ν) := by
  classical
  letI : IsFiniteMeasure ((v:ℝ≥0∞) • ν+(u:ℝ≥0∞) • μ):=⟨by simp [Measure.smul_apply, ENNReal.add_lt_top]⟩
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.finset_sum_apply,Measure.smul_apply,Measure.add_apply,smul_eq_mul,Measure.pi_pi]
  rw [Fintype.prod_add]
  apply sum_congr rfl
  intro S _
  rw [←Finset.prod_mul_prod_compl S (fun i=>coordinate S μ ν i (s i))]
  have h₁ : ∏i∈S,coordinate S μ ν i (s i)=∏i∈S,ν (s i) := prod_congr rfl (by intro i hi;simp [coordinate,hi])
  have h₂ : ∏i∈Sᶜ,coordinate S μ ν i (s i)=∏i∈Sᶜ,μ (s i) := prod_congr rfl (by intro i hi;simp [coordinate,Finset.mem_compl.mp hi])
  rw [h₁,h₂,Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  simp [weight,Finset.card_compl];ring

def tail {I:Type*} [Fintype I] (μ:I→Measure ℝ) (x:ℝ):ℝ≥0∞ :=
 (Measure.pi μ) {y | x<Deletion.root y}

theorem reindex {I J:Type*} [Fintype I] [Fintype J] (μ:J→Measure ℝ) [∀i,IsProbabilityMeasure (μ i)]
    (e:I≃J) (x:ℝ): tail (fun i=>μ (e i)) x=tail μ x := by
  let f:=MeasurableEquiv.piCongrLeft (fun _:J=>ℝ) e
  have h:=measurePreserving_piCongrLeft μ e
  have ms:Measurable (@Deletion.root J _):=by unfold Deletion.root;fun_prop
  have eq:=h.measure_preimage (s:={y| x<Deletion.root y}) (measurableSet_lt measurable_const ms).nullMeasurableSet
  unfold tail
  rw [←eq]
  congr 1
  ext y
  change x<Deletion.root y ↔ x<Deletion.root (f y)
  have E(i:I): f y (e i)=y i := by dsimp only [f]; apply MeasurableEquiv.piCongrLeft_apply_apply
  have a:=e.sum_comp (fun j=>f y j)
  have b:=e.sum_comp (fun j=>(f y j)^2)
  unfold Deletion.root
  simpa only [←a,←b,E]

def blocks (μ ν:Measure ℝ) (n k:ℕ) := @Sum.elim (Fin (n-k)) (Fin k) (Measure ℝ) (fun _=>μ) (fun _=>ν)

theorem fixed_mask {n:ℕ} (S:Finset (Fin n)) (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x:ℝ) :
 tail (coordinate S μ ν) x=tail (blocks μ ν n S.card) x := by
  classical
  let e₁ : Fin (n-S.card) ≃ ↥((S:Set (Fin n))ᶜ) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_compl_set];simp)).symm
  let e₂ : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let e:Fin (n-S.card) ⊕ Fin S.card ≃ Fin n :=
    (Equiv.sumComm _ _).trans ((Equiv.sumCongr e₂ e₁).trans (Equiv.Set.sumCompl (S:Set (Fin n))))
  rw [←reindex (coordinate S μ ν) e x]
  congr 1
  funext i
  cases i with
  | inl i =>
    change (if (e₁ i).val∈S then ν else μ)=μ
    exact if_neg (e₁ i).property
  | inr i =>
    change (if (e₂ i).val∈S then ν else μ)=ν
    exact if_pos (e₂ i).property

/-- The actual iid tail decomposes into binomial weights times samples with fixed
numbers of unmarked and marked entries. -/
theorem by_count (n:ℕ) (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (u v:ℝ≥0) (x:ℝ) :
 tail (fun _:Fin n=>(v:ℝ≥0∞) • ν+(u:ℝ≥0∞) • μ) x =
 ∑ k ∈range (n+1), (n.choose k:ℝ≥0∞)*weight u v n k*tail (blocks μ ν n k) x := by
  unfold tail
  rw [masks]
  simp only [Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul]
  change (∑ S:Finset (Fin n),weight u v n S.card*tail (coordinate S μ ν) x)=_
  simp_rw [fixed_mask]
  have h:=Finset.sum_powerset_apply_card (fun k=>weight u v n k*tail (blocks μ ν n k) x) (x:=(univ:Finset (Fin n)))
  simpa [nsmul_eq_mul,mul_assoc] using h

end
end SelfNormalized.CountedSampling
#print axioms SelfNormalized.CountedSampling.fixed_mask
