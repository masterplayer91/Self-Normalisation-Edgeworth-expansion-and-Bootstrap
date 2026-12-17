import HD44.SmoothProbe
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

def step : List E → (E → ℝ) → ℝ → E → ℝ
  | [], f, _, y => f y
  | v :: vs, f, h, y => (step vs f h (y + h • v) - step vs f h y) / h

def along (v : E) (f : E → ℝ) (y : E) := fderiv ℝ f y v

def jet : List E → (E → ℝ) → E → ℝ
  | [], f => f
  | v :: vs, f => jet vs (along v f)

lemma smooth_along (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (along v f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem smooth_jet (hf : ContDiffAt ℝ ∞ f x) (vs : List E) :
    ContDiffAt ℝ ∞ (jet vs f) x := by
  induction vs generalizing f with
  | nil => exact hf
  | cons v vs ih => exact ih (smooth_along hf v)

lemma derivative_step (hf : ContDiffAt ℝ ∞ f x) (v : E) (vs : List E) :
    ∀ᶠ z in 𝓝 ((x,(0:ℝ)),(0:ℝ)), HasDerivAt
      (fun t : ℝ => step vs f z.1.2 (z.1.1 + t • v))
      (step vs (along v f) z.1.2 (z.1.1 + z.2 • v)) z.2 := by
  induction vs with
  | nil =>
    have h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y :=
      (hf.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    have a : Tendsto (fun z : (E × ℝ) × ℝ => z.1.1 + z.2 • v) (𝓝 ((x,0),0)) (𝓝 x) := by
      have c : Continuous (fun z : (E × ℝ) × ℝ => z.1.1 + z.2 • v) := by fun_prop
      simpa using c.tendsto ((x,0),0)
    filter_upwards [a.eventually h] with z hz
    have d : HasDerivAt (fun t : ℝ => z.1.1 + t • v) v z.2 := by
      simpa using ((hasDerivAt_id' z.2).smul_const v).const_add z.1.1
    exact (hz.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt z.2 d
  | cons w vs ih =>
    let g := fun z : (E × ℝ) × ℝ => ((z.1.1 + z.1.2 • w,z.1.2),z.2)
    have a : Tendsto g (𝓝 ((x,0),0)) (𝓝 ((x,0),0)) := by
      have c : Continuous g := by unfold g; fun_prop
      simpa [g] using c.tendsto ((x,0),0)
    filter_upwards [a.eventually ih,ih] with z h k
    have d := (h.sub k).div_const z.1.2
    simp only [g] at d
    simpa only [step,add_right_comm z.1.1 (z.1.2 • w)] using d

lemma uniform_segment {R : (E × ℝ) × ℝ → Prop}
    (h : ∀ᶠ z in 𝓝 ((x,(0:ℝ)),(0:ℝ)), R z) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∀ t ∈ Set.Icc (0:ℝ) z.2, R (z,t) := by
  rw [nhds_prod_eq,eventually_prod_iff] at h
  obtain ⟨P,hp,Q,hq,imp⟩ := h
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hq
  have small : ∀ᶠ z in 𝓝 (x,(0:ℝ)), z.2 < b :=
    continuousAt_snd.eventually (gt_mem_nhds hb)
  filter_upwards [hp,small] with z p s
  exact fun t ht => imp p (sub ⟨ha.trans_le ht.1,ht.2.trans_lt s⟩)

end Steps

end HD44.Six.Counts.SparseRank
