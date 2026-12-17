import MixSplitCore
import BlockPath
import CubicWords
/-! Bounded derivatives on the augmented translation variables.
A single signed replacement commutes with directional derivatives. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ} {F : State p → ℝ}

def dir (F : State p → ℝ) (v x : State p) := fderiv ℝ F x v

def Reg : ℕ → ℝ → (State p → ℝ) → Prop
  | 0, C, F => Measurable F ∧ ∀ x, |F x| ≤ C
  | k+1, C, F => (∀ x, |F x| ≤ C) ∧ Differentiable ℝ F ∧ ∀ v, Reg k (C*‖v‖) (dir F v)

theorem Reg.bound (h : Reg k C F) : ∀ x, |F x| ≤ C := by
  cases k with
  | zero => exact h.2
  | succ k => exact h.1

theorem Reg.meas (h : Reg k C F) : Measurable F := by
  cases k with
  | zero => exact h.1
  | succ k => exact h.2.1.continuous.measurable

theorem Reg.nonneg (h : Reg k C F) : 0 ≤ C :=
  le_trans (abs_nonneg _) (h.bound 0)

theorem Reg.diff (h : Reg (k+1) C F) : Differentiable ℝ F := h.2.1

theorem Reg.next (h : Reg (k+1) C F) (v : State p) :
    Reg k (C*‖v‖) (dir F v) := h.2.2 v

theorem Reg.weaken {j : ℕ} (h : Reg k C F) (hj : j ≤ k) : Reg j C F := by
  induction j generalizing k C F with
  | zero => exact ⟨h.meas,h.bound⟩
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => exact ⟨h.bound,h.diff,fun v => ih (h.next v) (by omega)⟩

theorem Reg.op (h : Reg (k+1) C F) (x : State p) :
    ‖fderiv ℝ F x‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ h.nonneg
  intro v
  rw [Real.norm_eq_abs]
  exact (h.next v).bound x

theorem shift_integrable (P : RowLaw p) (h : Reg k C F) {w : Vec p → State p}
    (mw : Measurable w) (u : State p) :
    Integrable (fun x => F (u + w x)) (P : Measure (Vec p)) := by
  apply (integrable_const C).mono' (h.meas.comp (measurable_const.add mw)).aestronglyMeasurable
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h.bound _

theorem shift_derivative (P : RowLaw p) (h : Reg (k+1) C F) {w : Vec p → State p}
    (mw : Measurable w) (u : State p) :
    let μ := (P : Measure (Vec p))
    let f := fun u => ∫ x, F (u+w x) ∂μ
    DifferentiableAt ℝ f u ∧ ∀ v, dir f v u = ∫ x, dir F v (u + w x) ∂μ := by
  intro μ f
  let H := fun (u : State p) (x : Vec p) => fderiv ℝ F (u+w x)
  have hm : AEStronglyMeasurable (H u) μ :=
    ((measurable_fderiv ℝ F).comp (measurable_const.add mw)).aestronglyMeasurable
  have hi : Integrable (H u) μ :=
    (integrable_const C).mono' hm (ae_of_all _ fun _ => h.op _)
  have hd : HasFDerivAt f (∫ x, H u x ∂μ) u := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=fun y x => F (y+w x)) (F':=H) (bound:=fun _ => C)
      (ε:=1) one_pos _ (shift_integrable P h mw u) hm _ (integrable_const _)
    · refine ae_of_all _ fun x y _ => ?_
      have dy := ((h.diff (y+w x)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜:=ℝ) y).add_const (w x)))
      simpa [Function.comp_def,H] using dy
    · exact Eventually.of_forall fun y => (shift_integrable P h mw y).aestronglyMeasurable
    · exact ae_of_all _ fun _ _ _ => h.op _
  refine ⟨hd.differentiableAt,fun v => ?_⟩
  rw [dir,hd.fderiv,ContinuousLinearMap.integral_apply hi]
  rfl

theorem step_data_meas (p n : ℕ) : Measurable (dataStep (p:=p) n) := by
  have cm : Measurable (cutVec (p:=p) (√(n:ℝ))) := by
    apply measurable_pi_lambda; intro i
    exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).comp (measurable_pi_apply i)
  apply Measurable.prodMk (measurable_const.smul cm)
  apply measurable_pi_lambda; intro i
  exact measurable_const.mul (((measurable_pi_apply i).comp cm).pow_const _)

theorem step_gauss_meas (p n : ℕ) : Measurable (gaussStep (p:=p) n) := by
  unfold gaussStep; fun_prop

theorem delta_deriv (P R : RowLaw p) (n : ℕ) (h : Reg (k+1) C F) :
    Differentiable ℝ (delta P R n F) ∧ ∀ v, dir (delta P R n F) v = delta P R n (dir F v) := by
  have a := shift_derivative P h (step_data_meas p n)
  have b := shift_derivative R h (step_gauss_meas p n)
  constructor
  · exact fun x => (a x).1.sub (b x).1
  intro v
  funext x
  unfold delta
  rw [dir, fderiv_sub (a x).1 (b x).1, ContinuousLinearMap.sub_apply]
  exact congrArg₂ (· - ·) ((a x).2 v) ((b x).2 v)

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.delta_deriv
