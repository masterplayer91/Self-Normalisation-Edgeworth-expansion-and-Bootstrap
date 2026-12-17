import HD44.RBlockObservedSheetSum
import HD44.GJetProduct
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {D : Rows p p}
variable {q t M κ K η b ρ T A B C a H : ℝ} {F : Counts.Mat p} {W : Weights p C}
variable {x₀ : Slot p → ℝ} {I : Finset (Fin p)}
variable {δ L r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
variable {f g : E → ℝ} {z : E}

namespace Sheet

variable (d : Jet.Frame ι E) (x : E)

def pair (k : ℕ) (f g : E → ℝ) :=
  d.cost x k true f * d.cost x k false g + d.cost x k false f * d.cost x k true g

def branch (k : ℕ) (f g : E → ℝ) (i : ι) :=
  pair d x k (along (d.axis i) f) g +
    d.mark i * (d.cost x k false (along (d.axis i) f) * d.cost x k false g)

lemma branch_sum (k : ℕ) (f g : E → ℝ) :
    ∑ i, branch d x k f g i ≤ pair d x (k+1) f g := by
  have a : (∑ i, (d.cost x k true (along (d.axis i) f) +
      d.mark i * d.cost x k false (along (d.axis i) f))) ≤ d.cost x (k+1) true f :=
    d.layer x k true f
  have b : (∑ i, d.cost x k false (along (d.axis i) f)) ≤ d.cost x (k+1) false f := by
    simpa [Jet.Frame.fee] using d.layer x k false f
  have u := mul_le_mul a (d.mono x k false g) (d.pos x k false g) (d.pos x _ _ _)
  have v := mul_le_mul b (d.mono x k true g) (d.pos x k true g) (d.pos x _ _ _)
  refine le_trans ?_ (add_le_add u v)
  rw [sum_mul,sum_mul,←sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by unfold branch pair; ring)

lemma branch_edge (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (k : ℕ)
    (ih : ∀ f g : E → ℝ, ContDiffAt ℝ ∞ f x → ContDiffAt ℝ ∞ g x →
      d.cost x k true (f*g) ≤ 3^k * pair d x k f g) (i : ι) :
    d.cost x k true (along (d.axis i) (f*g)) +
      d.mark i * d.cost x k false (along (d.axis i) (f*g)) ≤
      3^k * (branch d x k f g i + branch d x k g f i) := by
  have sf := smooth_along hf (d.axis i)
  have sg := smooth_along hg (d.axis i)
  have h := Jet.Frame.along_prod x hf hg (d.axis i)
  rw [d.congr x _ _ h,d.congr x _ _ h]
  have s := d.cost_add x (sf.mul hg) (hf.mul sg) k
  have a := (s true).trans (add_le_add (ih _ _ sf hg) (ih _ _ hf sg))
  have b := (s false).trans (add_le_add (d.cost_prod x sf hg k false)
    (d.cost_prod x hf sg k false))
  refine (add_le_add a (mul_le_mul_of_nonneg_left b (d.nn _))).trans_eq ?_
  unfold branch pair
  ring

/-- Apply Leibniz with at most one charged occurrence over both factors. -/
theorem marked_product (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (k : ℕ) :
    d.cost x k true (f*g) ≤ 3^k * pair d x k f g := by
  induction k generalizing f g with
  | zero =>
    simp only [Jet.Frame.cost,Pi.mul_apply,abs_mul,pair,pow_zero,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ k ih =>
    have fp := d.pos x (k+1) true f
    have gp := d.pos x (k+1) true g
    have fu := d.pos x (k+1) false f
    have gu := d.pos x (k+1) false g
    have h : |(f*g) x| ≤ 3^k * pair d x (k+1) f g := by
      rw [Pi.mul_apply,abs_mul]
      have a := mul_le_mul (d.floor x (k+1) true f) (d.floor x (k+1) false g)
        (abs_nonneg _) fp
      have b := a.trans (le_add_of_nonneg_right (mul_nonneg fu gp))
      exact b.trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num)))
    have t := sum_le_sum (s:=univ) (fun i _ => branch_edge d x hf hg k
      (fun _ _ u v => ih u v) i)
    rw [←mul_sum,sum_add_distrib (f := branch d x k f g)] at t
    have e := t.trans (mul_le_mul_of_nonneg_left
      (add_le_add (branch_sum d x k f g) (branch_sum d x k g f)) (by positivity))
    rw [Jet.Frame.cost]
    refine (add_le_add h e).trans_eq ?_
    unfold pair
    rw [pow_succ]
    ring

end Sheet

end HD44.Six.Osc.Cubic.Observed.Canon
