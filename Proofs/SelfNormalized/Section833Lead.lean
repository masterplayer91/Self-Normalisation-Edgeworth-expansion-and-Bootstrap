import SelfNormalized.Section833Proxy
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


open Base
variable {p k l : ℕ} [NeZero k] [NeZero l] [NeZero (k+l)]
variable {B L r g s : ℝ}
namespace Weights
variable (w : Weights ι p) {P : ProbabilityMeasure (Vec p)}

/-- Replacing the deterministic displacement by a polynomial in the
population moments removes its dependence on the truncation of the score.
The spare deterministic part of the second radius pays the difference. -/
theorem lead_events (mom : Moments (P:Measure (Vec p)) M)
    (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L) (dn : 1 ≤ D)
    (rp : 0 < r) (rd : r ≤ D) (gn : 0 ≤ g) (gb : g ≤ B*√D)
    (sl : 1+|s| ≤ L*√D) (S : (Fin (k+l) → Vec p) → ℝ) (θ : ℝ) (τ : ℝ) :
    let N := k+l
    let d := √(r/(N:ℝ))
    let F := w.forms
    let H := scoreFn (P:Measure (Vec p)) τ d F.quad F.cube F.envelope w.lin
    let m₀ := ∫ v, lead d F.quad F.cube w.lin v ∂(P:Measure (Vec p))
    let V := fun x => S x + g*(empirical (F.fitted w.lin τ d (vectorMean x)) x - m₀)
    let Z := fun x => S x + g*empirical H x
    let R := fun x => w.radius N D M τ B L d H (halves k l x).1 +
                      w.radius N D M τ B L d H (halves k l x).2
    let μ := sample P N
    μ.real {x | V x < s} ≤ θ → θ ≤ μ.real {x | V x ≤ s} →
    |θ - μ.real {x | Z x ≤ s}| ≤ (6*M+M)*(r^2/N) + μ.real (closeBand Z R s) := by
  intro N d F H m₀ V Z R μ lo hi
  obtain ⟨_,_,E,e,h⟩ := w.matched_blocks (k:=k) (l:=l) mom mn τ rp.le
  refine le_trans (transfer E V Z R s θ ?_ lo hi) (add_le_add e le_rfl)
  intro x hx
  have i := h (halves k l x).1 (halves k l x).2 (by rw [recover_halves];exact hx)
  rw [recover_halves] at i
  let m₁ := ∫ v, population F.quad F.cube w.lin H d v ∂(P:Measure (Vec p))
  obtain ⟨pr,li,lz⟩ := w.projection mom mn
  have c0 := ((F.model (w.marginal mom) mn).compensate pr li lz τ d).2
  have b : |m₁-m₀| ≤ charge (6*M) M τ*(r/N) := by
    have ce : factor τ*(6*M+M+M) ≤ charge (6*M) M τ := by
      unfold charge factor
      exact le_add_of_nonneg_left (by positivity)
    refine c0.trans ?_
    rw [sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right ce (by positivity)
  let U := empirical (F.fitted w.lin τ d (vectorMean x)) x
  have j : V x-Z x = g*(U-(empirical H x+m₀)) := by
    change S x + g*(U-m₀) - (S x + g*empirical H x) = _
    ring
  rw [j]
  let x₁ := (halves k l x).1
  let x₂ := (halves k l x).2
  let W₁ := F.meanWidth w.lin τ d vectorMean x₁
  let W₂ := F.meanWidth w.lin τ d vectorMean x₂
  let c := charge (6*M) M τ*(r/N)
  have u : |U-(empirical H x+m₁)| ≤ c+W₁+W₂ := by
    apply le_of_mul_le_mul_left _ rp
    change |r*U - r*(empirical H x+m₁)| ≤ charge (6*M) M τ*(r^2/N)+r*(W₁+W₂) at i
    rw [←mul_sub,abs_mul,abs_of_pos rp] at i
    refine i.trans_eq ?_
    unfold c
    ring
  have β : |U-(empirical H x+m₀)| ≤ c+W₁+W₂+c := by
    refine (abs_sub_le _ (empirical H x+m₁) _).trans (add_le_add u ?_)
    rw [show empirical H x+m₁-(empirical H x+m₀)=m₁-m₀ by ring]
    exact b
  have x1 := (pad_control N mn bn ln dn rp.le rd gn gb sl
    (show 0 ≤ W₁ from block_nonneg _ τ d)
    (show (0:ℝ) ≤ 1 by norm_num) le_rfl τ (empirical H x₁)).1
  have x2 := (pad_control N mn bn ln dn rp.le rd gn gb sl
    (show 0 ≤ W₂ from block_nonneg _ τ d)
    (show (0:ℝ) ≤ 1 by norm_num) le_rfl τ (empirical H x₂)).1
  rw [abs_mul,abs_of_nonneg gn]
  refine (mul_le_mul_of_nonneg_left β gn).trans ?_
  rw [show g*(c+W₁+W₂+c) = g*(c+W₁)+g*(c+W₂) by ring]
  exact add_le_add x1 x2

#print axioms lead_events
end Weights

end OrdinaryWildThreeHalves.Calibration
