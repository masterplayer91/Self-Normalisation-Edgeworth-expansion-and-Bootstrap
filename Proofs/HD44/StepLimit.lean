import HD44.FiniteSteps
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Steps
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x : E}

theorem local_limit (hf : ContDiffAt ℝ ∞ f x) (vs : List E)
    (U : Set ℝ) (hu : U ∈ 𝓝 (jet vs f x)) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0 < z.2 → step vs f z.2 z.1 ∈ U := by
  induction vs generalizing f with
  | nil =>
    have ht : Tendsto Prod.fst (𝓝 (x,(0:ℝ))) (𝓝 x) := continuousAt_fst
    filter_upwards [ht.eventually (hf.continuousAt.eventually hu)] with z hz
    exact fun _ => hz
  | cons v vs ih =>
    have h := ih (smooth_along hf v) hu
    let g := fun z : (E × ℝ) × ℝ => (z.1.1 + z.2 • v,z.1.2)
    have a : Tendsto g (𝓝 ((x,0),0)) (𝓝 (x,0)) := by
      have c : Continuous g := by unfold g; fun_prop
      simpa [g] using c.tendsto ((x,0),0)
    filter_upwards [uniform_segment (a.eventually h),uniform_segment (derivative_step hf v vs)]
      with z near der
    intro pos
    obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ => step vs f z.2 (z.1 + t • v))
      (fun t : ℝ => step vs (along v f) z.2 (z.1 + t • v)) pos
      (fun r hr => (der r hr).continuousAt.continuousWithinAt)
      (fun r hr => der r (Set.Ioo_subset_Icc_self hr))
    have ok := near t (Set.Ioo_subset_Icc_self ht) pos
    simp only [g] at ok
    simp only [zero_smul,add_zero,sub_zero] at eq
    rw [eq] at ok
    exact ok

theorem limit (hf : ContDiffAt ℝ ∞ f x) (vs : List E) {y : ℕ → E}
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun k => step vs f (mesh k) (y k)) atTop (𝓝 (jet vs f x)) := by
  intro U hu
  have h := hy.prodMk_nhds mesh_zero
  exact (h.eventually (local_limit hf vs U hu)).mono fun k hk => hk (mesh_pos k)

lemma append (vs ws : List E) (f : E → ℝ) (h : ℝ) (x : E) :
    step (vs ++ ws) f h x = step vs (step ws f h) h x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append,step,ih]

lemma four (f : E → ℝ) (x v : E) (h : ℝ) :
    step [v,v,v,v] f h (x + (-(2*h)) • v) / 24 =
    delta4 (fun t => f (x + t • v)) h := by
  have a : -(2*h)+h = -h := by ring
  simp only [step,add_assoc,← add_smul,a,neg_add_cancel,zero_add,
    show h+h = 2*h by ring,delta4,zero_smul,add_zero]
  by_cases hn : h = 0
  · simp [hn]
  field_simp
  ring

lemma three (f : E → ℝ) (x v : E) (h : ℝ) :
    step [v,v,(2:ℝ) • v] f h (x + (-(2*h)) • v) / 12 =
    delta3 (fun t => f (x + t • v)) h := by
  have a : -(2*h)+h = -h := by ring
  simp only [step,smul_smul,show h*2 = 2*h by ring,add_assoc,← add_smul,a,
    neg_add_cancel,zero_add,show -h+2*h=h by ring,delta3,zero_smul,add_zero]
  by_cases hn : h = 0
  · simp [hn]
  field_simp
  ring

end Steps

end HD44.Six.Counts.SparseRank
