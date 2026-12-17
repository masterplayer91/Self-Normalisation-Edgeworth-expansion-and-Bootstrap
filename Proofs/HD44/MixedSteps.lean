import HD44.StepLimit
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

theorem general_limit (hf : ContDiffAt ℝ ∞ f x) (vs : List E) {y : ℕ → E} {s : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ k, 0 < s k) :
    Tendsto (fun k => step vs f (s k) (y k)) atTop (𝓝 (jet vs f x)) := by
  intro U hu
  have h := hy.prodMk_nhds hs
  exact (h.eventually (local_limit hf vs U hu)).mono fun k hk => hk (hp k)

def pair3 (v w : E) := [v,v,(2:ℝ) • v] ++ [w,w,(2:ℝ) • w]

lemma mixed (f : E → ℝ) (x v w : E) (h : ℝ) :
    step (pair3 v w) f h (x + (-(2*h)) • w + (-(2*h)) • v) / 144 =
    delta33 (fun s t => f (x + s • v + t • w)) h := by
  rw [pair3,append,show ∀ u : ℝ, u / 144 = u / 12 / 12 from fun u => by ring, three]
  have eq (s : ℝ) :
      step [w,w,(2:ℝ) • w] f h (x + (-(2*h)) • w + s • v) / 12 =
      delta3 (fun t => f (x + s • v + t • w)) h := by
    rw [add_right_comm]
    exact three _ _ _ _
  unfold delta33
  conv_rhs => arg 1; ext s; rw [← eq s]
  unfold delta3
  ring

lemma two (f : E → ℝ) (x v : E) (h : ℝ) :
    step [v,v] f h (x + (-h) • v) =
    (f (x + h • v) - 2*f x + f (x + (-h) • v))/h^2 := by
  simp only [step,add_assoc,← add_smul,neg_add_cancel,zero_add,
    show -h + (h + h) = h by ring,zero_smul,add_zero]
  by_cases hn : h = 0
  · simp [hn]
  field_simp
  ring

lemma mixed_limit (hf : ContDiffAt ℝ ∞ f x) (v w : E) :
    Tendsto (fun k => delta33 (fun s t => f (x + s • v + t • w)) (mesh k)) atTop
      (𝓝 (jet (pair3 v w) f x / 144)) := by
  have t : Tendsto (fun k => -(2*mesh k)) atTop (𝓝 0) := by
    simpa using (mesh_zero.const_mul 2).neg
  have e : Tendsto (fun k => x + (-(2*mesh k)) • w + (-(2*mesh k)) • v) atTop (𝓝 x) := by
    simpa using ((tendsto_const_nhds (x := x)).add (t.smul_const w)).add (t.smul_const v)
  simp_rw [← mixed]
  exact (limit hf _ e).div_const _

lemma four_limit (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    Tendsto (fun k => delta4 (fun s => f (x + s • v)) (mesh k)) atTop
      (𝓝 (jet [v,v,v,v] f x / 24)) := by
  have t : Tendsto (fun k => -(2*mesh k)) atTop (𝓝 0) := by
    simpa using (mesh_zero.const_mul 2).neg
  have e : Tendsto (fun k => x + (-(2*mesh k)) • v) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (t.smul_const v)
  simp_rw [← four]
  exact (limit hf _ e).div_const _

end Steps

end HD44.Six.Counts.SparseRank
