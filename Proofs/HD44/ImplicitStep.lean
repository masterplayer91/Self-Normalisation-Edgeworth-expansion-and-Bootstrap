import HD44.FittedDerivatives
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

variable {a b r : E → ℝ}

def residual (a b r : E → ℝ) : List E → E → ℝ
  | [] => r
  | w :: ws => residual a (along w b) (fun y => b y * along w a y + along w r y) ws

lemma diff_near (h : ContDiffAt ℝ ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((h.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ h =>
    h.differentiableAt le_rfl

theorem differentiate_relation (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hr : ContDiffAt ℝ ∞ r x) (eq : ∀ᶠ y in 𝓝 x, a y * b y + r y = 0) (vs : List E) :
    ∀ᶠ y in 𝓝 x, a y * jet vs b y + residual a b r vs y = 0 := by
  induction vs generalizing b r with
  | nil => exact eq
  | cons v vs ih =>
    apply ih (smooth_along hb v) ((hb.mul (smooth_along ha v)).add (smooth_along hr v))
    filter_upwards [diff_near ha,diff_near hb,diff_near hr,eq.eventually_nhds]
      with y da db dr hy
    have d := (da.hasFDerivAt.mul db.hasFDerivAt).add dr.hasFDerivAt
    have zero := (d.congr_of_eventuallyEq (f₁ := fun _ => (0:ℝ))
      (EventuallyEq.symm hy)).unique (hasFDerivAt_const 0 y)
    have e := DFunLike.congr_fun zero v
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      ContinuousLinearMap.zero_apply] at e
    unfold along
    linarith only [e]

variable {F : E × ℝ → ℝ} {u : E → ℝ} {α : ℝ}
def vertical (F : E × ℝ → ℝ) (u : E → ℝ) (x : E) := along (0,1) F (x,u x)
def horizontal (F : E × ℝ → ℝ) (u : E → ℝ) (v x : E) := along (v,0) F (x,u x)

theorem implicit_first (hf : ContDiffAt ℝ ∞ F (x,u x)) (hu : ContDiffAt ℝ ∞ u x)
    (eq : ∀ᶠ y in 𝓝 x, F (y,u y) = α) (v : E) :
    ∀ᶠ y in 𝓝 x, vertical F u y * along v u y + horizontal F u v y = 0 := by
  let line := fun y => (y,u y)
  have c : ContinuousAt line x := continuousAt_id.prodMk_nhds hu.continuousAt
  filter_upwards [diff_near hu,c.eventually (diff_near hf),eq.eventually_nhds] with y du df hy
  have d := df.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk du.hasFDerivAt)
  have zero := (d.congr_of_eventuallyEq (f₁ := fun _ => α)
    (EventuallyEq.symm hy)).unique (hasFDerivAt_const α y)
  have e := DFunLike.congr_fun zero v
  change fderiv ℝ F (y,u y) (v,along v u y) = 0 at e
  rw [show (v,along v u y) = (along v u y) • ((0:E),(1:ℝ)) + (v,0) by simp,
    map_add,map_smul,smul_eq_mul,mul_comm] at e
  exact e

theorem implicit_all (hf : ContDiffAt ℝ ∞ F (x,u x)) (hu : ContDiffAt ℝ ∞ u x)
    (eq : ∀ᶠ y in 𝓝 x, F (y,u y) = α) (v : E) (vs : List E) :
    vertical F u x * jet (v::vs) u x +
      residual (vertical F u) (along v u) (horizontal F u v) vs x = 0 := by
  have path : ContDiffAt ℝ ∞ (fun y => (y,u y)) x := contDiffAt_id.prodMk hu
  have a := (smooth_along hf (0,1)).comp x path
  have r := (smooth_along hf (v,0)).comp x path
  exact (differentiate_relation a (smooth_along hu v) r (implicit_first hf hu eq v) vs).self_of_nhds

end Steps

end HD44.Six.Counts.SparseRank
