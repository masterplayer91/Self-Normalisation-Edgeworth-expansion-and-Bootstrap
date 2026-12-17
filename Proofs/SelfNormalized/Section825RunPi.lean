import SelfNormalized.Section825RunSolo
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

variable [MeasurableSpace Ω]
theorem row_prod (μ:Measure Ω) [IsProbabilityMeasure μ] (f:Ω→ℝ) (fi:Integrable f μ)
    (D:Finset (Fin n)) :
    let Q := Measure.pi (fun _ : Fin n => μ)
    Integrable (fun x=>∏i ∈ D,f (x i)) Q ∧
    (∫ x, ∏i ∈ D,f (x i) ∂Q) = (∫ y,f y ∂μ)^D.card := by
  intro Q
  let F := fun (i:Fin n) (y:Ω)=> if i∈D then f y else 1
  let ms:∀_:Fin n,MeasureSpace Ω:=fun _=>⟨μ⟩
  have sf:∀i:Fin n,@SigmaFinite Ω _ (@MeasureSpace.volume Ω (ms i)) := fun _=>inferInstanceAs (SigmaFinite μ)
  have ints (i:Fin n): Integrable (F i) μ := by
    by_cases hi:i∈D
    · simpa [F,hi] using fi
    simp [F,hi]
  have e(x:Fin n→Ω):(∏i ∈ D,f (x i))=∏i,F i (x i):=by
    simp [F,←Finset.prod_filter]
  simp_rw [e]
  have int1:=@Integrable.fintype_prod_dep ℝ _ (Fin n) _ (fun _=>Ω) F ms sf ints
  have hz:=@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>Ω) F ms sf
  refine ⟨int1,hz.trans ?_⟩
  change (∏i,∫y,F i y ∂μ)=_
  have eq(i:Fin n):(∫y,F i y ∂μ)=if i∈D then (∫y,f y ∂μ) else 1:=by
    by_cases hi:i∈D <;> simp [F,hi]
  simp [eq,←Finset.prod_filter]

def distinctFour (f:Ω→ℝ) (x:Fin n→Ω):=
  ∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, ∏ i ∈ D, f (x i)

theorem distinct_mean (μ:Measure Ω) [IsProbabilityMeasure μ] (f:Ω→ℝ) (fi:Integrable f μ) (n:ℕ) :
    let Q := Measure.pi (fun _ : Fin n => μ)
    Integrable (distinctFour f) Q ∧
    (∫ x, distinctFour f x ∂Q) = (n.choose 4:ℝ)*(∫ y,f y ∂μ)^4 := by
  intro Q
  unfold distinctFour
  refine ⟨integrable_finset_sum _ (fun D _=>(row_prod μ f fi D).1),?_⟩
  rw [integral_finset_sum _ (fun D _=>(row_prod μ f fi D).1)]
  have h := Finset.sum_congr (s₁:=(Finset.univ : Finset (Fin n)).powersetCard 4)
    (g:=fun _=>(∫ y,f y ∂μ)^4) rfl (fun D h=> (row_prod μ f fi D).2.trans (by
      rw [(Finset.mem_powersetCard.mp h).2]))
  exact h.trans (by simp)
end SelfNormalized.TwoRunBounds
end
