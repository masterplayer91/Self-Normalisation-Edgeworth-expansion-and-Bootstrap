import HD44.Refresh
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
open scoped Classical
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B : ℝ} {P : RowLaw p}
variable {E Ω ι ι' : Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A bounded measurable complex random variable, for each fixed n and p. -/
structure Bdd (f : Ω → ℂ) : Prop where
  m : Measurable f
  cap : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C

variable {f g : Ω → ℂ}

theorem Bdd.int (hf : Bdd f) (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable f μ :=
  let ⟨_,_,h⟩ := hf.cap
  complex_bdd hf.m h

theorem Bdd.const (z : ℂ) : Bdd (fun _ : Ω => z) :=
  ⟨measurable_const,‖z‖,norm_nonneg _,fun _ => le_rfl⟩

theorem Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x+g x) := by
  obtain ⟨a,ap,af⟩ := hf.cap
  obtain ⟨b,bp,bg⟩ := hg.cap
  exact ⟨hf.m.add hg.m,a+b,by positivity,fun x =>
    (norm_add_le ..).trans (add_le_add (af x) (bg x))⟩

theorem Bdd.mul (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x*g x) := by
  obtain ⟨a,ap,af⟩ := hf.cap
  obtain ⟨b,bp,bg⟩ := hg.cap
  exact ⟨hf.m.mul hg.m,a*b,by positivity,fun x =>
    (norm_mul ..).trans_le (mul_le_mul (af x) (bg x) (norm_nonneg _) ap)⟩

theorem Bdd.ex (hf : Bdd f) : Bdd (fun x => Complex.exp (f x)) := by
  obtain ⟨a,ap,af⟩ := hf.cap
  exact ⟨Complex.continuous_exp.measurable.comp hf.m,exp a,by positivity,fun x =>
    (Complex.norm_exp _).trans_le (exp_le_exp.mpr ((Complex.re_le_norm _).trans (af x)))⟩

theorem Bdd.comp {h : E → Ω} (hf : Bdd f) (hm : Measurable h) : Bdd (fun y => f (h y)) := by
  obtain ⟨a,ap,af⟩ := hf.cap
  exact ⟨hf.m.comp hm,a,ap,fun y => af _⟩

theorem Bdd.sum {h : ι → Ω → ℂ} (hh : ∀ i, Bdd (h i)) (S : Finset ι) :
    Bdd (fun x => ∑ i ∈ S,h i x) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Bdd.const (Ω:=Ω) 0)
  | @insert i S hi ih => simpa only [sum_insert hi] using (hh i).add ih

theorem Bdd.prod {h : ι → Ω → ℂ} (hh : ∀ i, Bdd (h i)) (S : Finset ι) :
    Bdd (fun x => ∏ i ∈ S,h i x) := by
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using (Bdd.const (Ω:=Ω) 1)
  | @insert i S hi ih => simpa only [prod_insert hi] using (hh i).mul ih

theorem mark_deriv (hf : Bdd f) (hg : Bdd g) (z : ℂ) :
    HasDerivAt (fun y : ℂ => ∫ x,f x * Complex.exp (y*g x) ∂μ)
      (∫ x,f x * (Complex.exp (z*g x)*g x) ∂μ) z := by
  obtain ⟨a,ap,af⟩ := hf.cap
  obtain ⟨b,bp,bg⟩ := hg.cap
  have h (y : ℂ) := ((Bdd.const y).mul hg).ex
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun y x => f x * Complex.exp (y*g x))
    (F':=fun y x => f x * (Complex.exp (y*g x)*g x))
    (bound:=fun _ => a*(exp ((‖z‖+1)*b)*b)) zero_lt_one
    (Eventually.of_forall fun y => (hf.mul (h y)).m.aestronglyMeasurable)
    ((hf.mul (h z)).int μ) (hf.mul ((h z).mul hg)).m.aestronglyMeasurable ?_
    (integrable_const _) ?_).2
  · filter_upwards with x
    intro y hy
    have l : ‖y‖ ≤ ‖z‖+1 := by
      have r := norm_sub_norm_le y z
      rw [←dist_eq_norm] at r
      linarith [Metric.mem_ball.mp hy]
    rw [norm_mul,norm_mul,Complex.norm_exp]
    refine mul_le_mul (af x) (mul_le_mul (exp_le_exp.mpr ?_) (bg x) (norm_nonneg _) (exp_pos _).le)
      (by positivity) ap
    exact (Complex.re_le_norm _).trans ((norm_mul ..).trans_le
      (mul_le_mul l (bg x) (norm_nonneg _) (by positivity)))
  · filter_upwards with x
    intro y _
    simpa only [one_mul] using (((hasDerivAt_id' y).mul_const (g x)).cexp.const_mul (f x))

end HD44.Six.MarkLF
