import MixSmoothShift
import FixedTailIntegral
import FixedPhysicalBands
import Mathlib.Analysis.Calculus.ContDiff.Bounds
noncomputable section
namespace SelfNormalized.FixedEndpoint.Smooth
open Specification Experiments RowCoefficient CutProjection ShiftedInversion FixedDimension MeasureTheory Real Filter Finset Cramer OperatorCylinder
open scoped BigOperators Topology ContDiff
variable {p k n m : ℕ} {q M b ρ L σ : ℝ}
set_option maxHeartbeats 900000

def signVec (s : Fin k → Bool) : V k := fun i => if s i then 1 else -1

theorem signVec_abs (s : Fin k → Bool) (i : Fin k) : |signVec s i| = 1 := by
  unfold signVec; split <;> norm_num

theorem signVec_dot (s : Fin k → Bool) : dot (signVec s) (signVec s) = k := by
  have e (i) : signVec s i * signVec s i = 1 := by unfold signVec; split <;> norm_num
  simp [dot,e]

theorem signVec_exists (y : V k) : ∃ s, dot (signVec s) y = ∑ i,|y i| := by
  refine ⟨fun i => decide (0 ≤ y i),?_⟩
  apply sum_congr rfl;intro i _
  simp only [signVec,decide_eq_true_eq]
  split
  · next h => rw [one_mul,abs_of_nonneg h]
  · next h => rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

def pole (a : V k) (u : ℝ) (y : V k) := (exp (-dot a y+u):ℂ)

theorem pole_diff (a : V k) (u : ℝ) (j : ℕ) : ContDiff ℝ (j:ℕ) (pole a u) := by
  have pd : ContDiff ℝ (j:ℕ) (fun y => dot a y) := by
    have e : (fun y => dot a y) = fun y => (2*π)*pair k a y := by
      funext y
      rw [pair_apply,←mul_assoc,mul_inv_cancel₀ (by positivity : 2*π≠0),one_mul]
      simp [dot,mul_comm]
    rw [e]; exact contDiff_const.mul (pair k a).contDiff
  exact Complex.ofRealCLM.contDiff.comp ((pd.neg.add contDiff_const).exp)

theorem pole_deriv (a : V k) (u : ℝ) (y : V k) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (pole a u) y‖ =
    exp (-dot a y+u) * ‖iteratedFDeriv ℝ j (pole a 0) 0‖ := by
  have e : (fun x => pole a u (x+y)) = (exp (-dot a y+u):ℝ) • pole a 0 := by
    funext x
    rw [Pi.smul_apply,Complex.real_smul,pole,pole,←Complex.ofReal_mul,←exp_add]
    simp [dot,mul_add,sum_add_distrib];ring
  have v := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=pole a u) j y 0
  rw [zero_add,e,iteratedFDeriv_const_smul_apply (pole_diff a 0 j).contDiffAt] at v
  rw [←v]
  exact (norm_smul (exp (-dot a y+u)) (iteratedFDeriv ℝ j (pole a 0) 0)).trans
    (by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)])

def Strong (j : ℕ) (C : ℝ) (f : V k → ℝ) : Prop :=
  ContDiff ℝ (j:ℕ) f ∧ ∀ i ≤ j, ∀ y, ‖iteratedFDeriv ℝ i f y‖ ≤ C * exp (-(∑ l, |y l|))

theorem globalize (k D : ℕ) (B : ℕ → ℝ) (bn : ∀ j, 0 ≤ B j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℝ), u ≤ k → ∀ F : V k → ℝ,
    (∀ s : Fin k → Bool, ∃ f : V k → ℂ, ContDiff ℝ (D:ℕ) f ∧
      (∀ i ≤ D, ∀ y, ‖iteratedFDeriv ℝ i f y‖ ≤ B i) ∧
      (∀ y, (F y:ℂ) = pole (signVec s) u y * f y)) → Strong D C F := by
  let P := fun (s : Fin k → Bool) (i : ℕ) => ‖iteratedFDeriv ℝ i (pole (signVec s) 0) 0‖
  let Q := fun (s : Fin k → Bool) (j : ℕ) => ∑ i ∈ range (j+1),
    (j.choose i:ℝ)* (exp (k:ℝ)*P s i) * B (j-i)
  have Qn (s j) : 0 ≤ Q s j := sum_nonneg fun i _ =>
    mul_nonneg (by unfold P;positivity) (bn _)
  let C := ∑ s, ∑ j ∈ range (D+1), Q s j
  have cn : 0 ≤ C := sum_nonneg fun s _ => sum_nonneg fun j _ => Qn s j
  refine ⟨1+C,by positivity,?_⟩
  intro u uk F all
  have sm : ContDiff ℝ (D:ℕ) F := by
    obtain ⟨f,hf,_,eq⟩ := all (fun _ => true)
    have q := Complex.reCLM.contDiff.comp ((pole_diff (signVec (k:=k) (fun _=>true)) u D).mul hf)
    have eq' : F = (Complex.reCLM ∘ fun y => pole (signVec (fun _=> true)) u y * f y) := by
      funext y
      change F y = Complex.re (pole (signVec (fun _ => true)) u y * f y)
      rw [←eq,Complex.ofReal_re]
    rw [eq'];exact q
  refine ⟨sm,?_⟩
  intro j hj y
  obtain ⟨s,hs⟩ := signVec_exists y
  obtain ⟨f,hf,bb,eq⟩ := all s
  have jd : (j:WithTop ℕ∞) ≤ (D:ℕ) := by exact_mod_cast hj
  have e : Complex.ofRealLI ∘ F = fun y => pole (signVec s) u y * f y := funext eq
  rw [← Complex.ofRealLI.norm_iteratedFDeriv_comp_left sm.contDiffAt jd,e]
  apply (norm_iteratedFDeriv_mul_le (pole_diff _ u D) hf y jd).trans
  let R := exp (-(∑ l,|y l|))
  have en (i : ℕ) : ‖iteratedFDeriv ℝ i (pole (signVec s) u) y‖ ≤ exp (k:ℝ)*P s i*R := by
    rw [pole_deriv,hs,exp_add]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr uk) (exp_pos _).le) (norm_nonneg _)).trans_eq
    dsimp [R,P];ring
  have each (i) (_ : i ∈ range (j+1)) :
      (j.choose i:ℝ) * ‖iteratedFDeriv ℝ i (pole (signVec s) u) y‖ * ‖iteratedFDeriv ℝ (j-i) f y‖ ≤
      (j.choose i:ℝ) * (exp (k:ℝ)*P s i) * B (j-i) * R := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (en i) (Nat.cast_nonneg _))
      (bb _ (by omega) y) (norm_nonneg _) (by unfold P R; positivity)).trans_eq
    ring
  have q1 : Q s j ≤ C := by
    have t : Q s j ≤ ∑ l ∈ range (D+1), Q s l :=
      single_le_sum (f:=Q s) (fun l _ => Qn s l) (mem_range.mpr (by omega))
    exact t.trans (single_le_sum (f:=fun s => ∑ l ∈ range (D+1), Q s l)
      (fun s _ => sum_nonneg fun l _ => Qn s l) (mem_univ s))
  apply (sum_le_sum each).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (q1.trans (le_add_of_nonneg_left zero_le_one)) (exp_pos _).le

end SelfNormalized.FixedEndpoint.Smooth
#print axioms SelfNormalized.FixedEndpoint.Smooth.globalize
