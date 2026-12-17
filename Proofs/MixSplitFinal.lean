import MixSplitZero
import MixSplitFacts
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

theorem fd_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℕ → X → ℝ) (fi : ∀ j, Integrable (f j) μ) (s i : ℕ) :
    Integrable (fun x => fd (fun j => f j x) s i) μ ∧
      fd (fun j => ∫ x, f j x ∂μ) s i = ∫ x, fd (fun j => f j x) s i ∂μ := by
  induction s generalizing i with
  | zero => exact ⟨fi i,rfl⟩
  | succ s ih =>
    refine ⟨(ih (i+1)).1.sub (ih i).1,?_⟩
    simp only [fd,(ih (i+1)).2,(ih i).2]
    rw [integral_sub (ih (i+1)).1 (ih i).1]

theorem fd_delta (P Q : RowLaw p) (n : ℕ) (f : ℕ → State p → ℝ)
    (hm : ∀ j, Measurable (f j)) (hb : ∀ j u, |f j u| ≤ 1) (s i : ℕ) (u : State p) :
    fd (fun j => delta P Q n (f j) u) s i =
      delta P Q n (fun v => fd (fun j => f j v) s i) u := by
  have ii (R : RowLaw p) (g : Vec p → State p) (mg : Measurable g) (j : ℕ) :
      Integrable (fun x => f j (u + g x)) (R : Measure (Vec p)) := by
    apply (integrable_const (1:ℝ)).mono' ((hm j).comp (measurable_const.add mg)).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]; exact hb _ _
  unfold delta
  rw [fd_sub]
  exact congrArg₂ (· - ·) (fd_integral _ (ii P _ (data_meas n)) s i).2
    (fd_integral _ (ii Q _ (gauss_meas n)) s i).2

theorem shifted_fd {d : ℝ → ℝ} (md : Measurable d)
    {B : Set (Vec p)} (mb : MeasurableSet B)
    (L : ℝ) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {n N i s : ℕ} (hn : N ≤ n) (h : i+s ≤ N) (u : State p) :
    fd (fun j => residual d L P A B n i j (N-j) u) s i =
      (delta P (gaussLaw A) n)^[s] (residual d L P A B n i i (N-(i+s))) u := by
  induction s generalizing N u with
  | zero => rfl
  | succ s ih =>
    let F := fun j => residual d L P A B n i j (N-1-j)
    rw [fd_step]
    have idj (j : ℕ) (ij : i ≤ j) (js : j ≤ i+s) :
        residual d L P A B n i (j+1) (N-(j+1)) u - residual d L P A B n i j (N-j) u =
          delta P (gaussLaw A) n (F j) u := by
      rw [show N-(j+1)=N-1-j by omega,show N-j=N-1-j+1 by omega]
      exact residual_step md mb L P A ij (by omega) _ _
    apply (fd_congr (a:=fun j =>
      residual d L P A B n i (j+1) (N-(j+1)) u - residual d L P A B n i j (N-j) u)
      (g:=fun j => delta P (gaussLaw A) n (F j) u) idj).trans
    rw [fd_delta P (gaussLaw A) n F (fun j => residual_meas md mb L P A _ _ _ _)
      (fun j => residual_bound d B L P A _ _ _ _)]
    have eq : (fun v => fd (fun j => F j v) s i) =
        (delta P (gaussLaw A) n)^[s] (residual d L P A B n i i (N-1-(i+s))) :=
      funext fun v => ih (N:=N-1) (by omega) (by omega) v
    rw [eq,Function.iterate_succ_apply',show N-1-(i+s) = N-(i+(s+1)) by omega]

/-- Exact representation of the signed mixed block on the retained event,
including the zero-Gaussian case and arbitrary measurable boundaries. -/
theorem retained_fd {d : ℝ → ℝ} (md : Measurable d)
    {B : Set (Vec p)} (mb : MeasurableSet B)
    (L : ℝ) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {n i s : ℕ} (h : i+s ≤ n) :
    fd (retainedStage d L P A B n i) s i =
      (delta P (gaussLaw A) n)^[s] (residual d L P A B n i i (n-(i+s))) 0 := by
  have eq : retainedStage d L P A B n i =
      (fun j => residual d L P A B n i j (n-j) 0) :=
    funext fun j => retained_eq mb L P A n i j
  rw [eq]
  exact shifted_fd md mb L P A le_rfl h _

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.retained_fd
