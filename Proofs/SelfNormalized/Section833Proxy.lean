import SelfNormalized.Section833Event
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


open Base
variable {p k l : ℕ} [NeZero k] [NeZero l] [NeZero (k+l)]
variable {B L r g s : ℝ}

-- The same deterministic decomposition as WildTangentStrip.halves in Section 4.1.
def halves (k m:ℕ) (x:Fin (k+m)→α):(Fin k→α)×(Fin m→α):=
 (fun i=>x (Fin.castAdd m i),fun i=>x (Fin.natAdd k i))

theorem recover_halves {k m:ℕ} (x:Fin (k+m)→α):
    Fin.append (halves k m x).1 (halves k m x).2=x:=by
  funext i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · rw [Fin.append_left];rfl
  · rw [Fin.append_right];rfl

namespace Weights
variable (w : Weights ι p) {P : ProbabilityMeasure (Vec p)}

def radius (n : ℕ) (D M τ B L d : ℝ) (H : Vec p → ℝ) {b : ℕ} (x : Fin b → Vec p) :=
  pad n D M τ B L (w.forms.meanWidth w.lin τ d vectorMean x) (empirical H x^2)/√D

/-- Comparison of two actual events for any statistic S on the same rows.
The band probability is displayed explicitly. The first event uses the
polynomial at a deterministic level, not the doubly fitted bootstrap rank. -/
theorem proxy_events (mom : Moments (P:Measure (Vec p)) M)
    (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L) (dn : 1 ≤ D)
    (rp : 0 < r) (rd : r ≤ D) (gn : 0 ≤ g) (gb : g ≤ B*√D)
    (sl : 1+|s| ≤ L*√D) (S : (Fin (k+l) → Vec p) → ℝ) (θ : ℝ) (τ : ℝ) :
    let N := k+l
    let d := √(r/(N:ℝ))
    let F := w.forms
    let H := scoreFn (P:Measure (Vec p)) τ d F.quad F.cube F.envelope w.lin
    let m₀ := ∫ v, population F.quad F.cube w.lin H d v ∂(P:Measure (Vec p))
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
  let U := empirical (F.fitted w.lin τ d (vectorMean x)) x
  have j : V x-Z x = g*(U-(empirical H x+m₀)) := by
    change S x + g*(U-m₀) - (S x + g*empirical H x) = _
    ring
  rw [j]
  apply price_pair mn bn ln dn rp rd gn gb sl _ _ i
  · exact block_nonneg _ τ d
  · exact block_nonneg _ τ d

#print axioms proxy_events
end Weights

end OrdinaryWildThreeHalves.Calibration
