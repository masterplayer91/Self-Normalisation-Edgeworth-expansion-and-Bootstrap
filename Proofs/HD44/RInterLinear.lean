import HD44.GaussianRelative
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open Steps Laplace
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

namespace Exchange
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : V} {c : V → ℝ}
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} {X : ι → Ω → ℝ} {H w : Ω → ℝ} {k : ℕ} {t : V → ι → ℝ}


theorem step_add_sum (vs : List V) (a : ι → ℝ) (f : V → ℝ) (g : ι → V → ℝ)
    (h : ℝ) (x : V) :
    step vs (fun y => f y + ∑ i,a i*g i y) h x =
      step vs f h x + ∑ i,a i * step vs (g i) h x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp only [step,ih,add_sub_add_comm (step vs f h _) _ (step vs f h _),
      add_div,←sum_sub_distrib,Finset.sum_div]
    congr 1
    apply sum_congr rfl
    intro i hi
    ring

theorem jet_add_sum (vs : List V) (a : ι → ℝ) {f : V → ℝ} {g : ι → V → ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ∀ i, ContDiffAt ℝ ∞ (g i) x) :
    jet vs (fun y => f y + ∑ i,a i*g i y) x =
      jet vs f x + ∑ i,a i * jet vs (g i) x := by
  have hx : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have h : ContDiffAt ℝ ∞ (fun y => f y + ∑ i,a i*g i y) x :=
    hf.add (ContDiffAt.sum fun i _ => contDiffAt_const.mul (hg i))
  have u := Steps.limit h vs hx
  simp_rw [step_add_sum] at u
  have b := (Steps.limit hf vs hx).add
    (tendsto_finset_sum (s:=univ) fun i _ => (Steps.limit (hg i) vs hx).const_mul (a i))
  exact tendsto_nhds_unique u b

def price (c : V → ℝ) (t : V → ι → ℝ) (v : V) (i : ι) (y : V) :=
  c y * fderiv ℝ t y v i

lemma diff_pi (hs : ContDiffAt ℝ ∞ t x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ t y :=
  ((hs.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ h =>
    h.differentiableAt le_rfl

theorem smooth_price (hc : ContDiffAt ℝ ∞ c x) (hs : ContDiffAt ℝ ∞ t x)
    (v : V) (i : ι) : ContDiffAt ℝ ∞ (price c t v i) x := by
  have h : ContDiffAt ℝ ∞ (fun y => fderiv ℝ t y v) x :=
    (hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  exact hc.mul (contDiffAt_pi.mp h i)

end Exchange
end HD44.Six.Counts.SparseRank.Tilt.Jet
