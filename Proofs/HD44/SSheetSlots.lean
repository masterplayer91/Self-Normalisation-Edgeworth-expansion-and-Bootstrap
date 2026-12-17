import HD44.SSheetCap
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

variable {s v : ℝ} {Y : Rows n p} {l : Fin p}
open TrialPoly (pulse)

namespace Sheet

lemma pulse_nn (l : Fin p) (sn : 0 ≤ s) (i : Fin p) : 0 ≤ pulse l s i := by
  unfold pulse
  split <;> simp [sn]

lemma mark_four (t : Jet.Tuple p 4) (l : Fin p) (s : ℝ) :
    mark l s (.fourth (t 0) (t 1) (t 2) (t 3)) = ∑ i, pulse l s (t i) := by
  simp only [mark,Slot.lab,Fin.sum_univ_succ]
  simp [pulse,mul_add,mul_ite]

lemma mark_pair (t : Jet.Tuple p 6) (l : Fin p) (sn : 0 ≤ s) :
    mark l s (.third (t 0) (t 1) (t 2)) + mark l s (.third (t 3) (t 4) (t 5))
      ≤ 2 * ∑ i, pulse l s (t i) := by
  have h (i j k : Fin p) : mark l s (.third i j k) =
      pulse l s i + (pulse l s j + (pulse l s k + pulse l s k)) := by
    simp only [mark,Slot.lab,Fin.sum_univ_succ]
    simp [pulse,mul_add,mul_ite]
  rw [h,h]
  simp only [Fin.sum_univ_succ]
  change _ ≤ 2 * (pulse l s (t 0) + (pulse l s (t 1) + (pulse l s (t 2) +
    (pulse l s (t 3) + (pulse l s (t 4) + (pulse l s (t 5) + 0))))))
  linarith only [pulse_nn l sn (t 0),pulse_nn l sn (t 1),
    pulse_nn l sn (t 3),pulse_nn l sn (t 4)]

def Prices (d : Jet.Frame ι E) (z : E) (f : E → ℝ) (A : ℝ) : Prop :=
  d.cost z 4 false f ≤ 5000 ∧ d.cost z 4 true f ≤ 5000*(1+A)

lemma price_four (hc : SlotCap P n x₀) (l : Fin p) (sn : 0 ≤ s)
    (t : Jet.Tuple p 4) :
    Prices (slotFrame (mark l s) (mark_nn l sn)) x₀
      (fun y => coord4 P n y t) (∑ i, pulse l s (t i)) := by
  let u := Slot.fourth (t 0) (t 1) (t 2) (t 3)
  have hn := mark_nn l sn u
  have b : |addCenter P n x₀ u| ≤ 4 := hc.1 t
  unfold Prices coord4
  rw [slot_cost P n x₀ l sn,slot_cost P n x₀ l sn,←mark_four]
  change |addCenter P n x₀ u| + 1 + 0 ≤ 5000 ∧
    |addCenter P n x₀ u| + 1 + mark l s u ≤ 5000 * (1 + mark l s u)
  constructor <;> linarith only [b,hn]

lemma price_pair (hc : SlotCap P n x₀) (l : Fin p) (sn : 0 ≤ s)
    (t : Jet.Tuple p 6) :
    Prices (slotFrame (mark l s) (mark_nn l sn)) x₀
      (fun y => coord33 P n y t) (∑ i, pulse l s (t i)) := by
  let d := slotFrame (mark l s) (mark_nn l sn)
  let u := Slot.third (t 0) (t 1) (t 2)
  let v := Slot.third (t 3) (t 4) (t 5)
  let F := fun w y => addCenter P n y w
  have sm (w) : ContDiffAt ℝ ∞ (F w) x₀ := (smooth_add P n w).contDiffAt
  have c (w : Slot p) (b : |F w x₀| ≤ 4) :
      d.cost x₀ 4 false (F w) ≤ 5 ∧ d.cost x₀ 4 true (F w) ≤ 5 + mark l s w := by
    unfold F d at *
    rw [slot_cost P n x₀ l sn,slot_cost P n x₀ l sn]
    change |addCenter P n x₀ w| + 1 + 0 ≤ 5 ∧
      |addCenter P n x₀ w| + 1 + mark l s w ≤ 5 + mark l s w
    constructor <;> linarith only [b]
  obtain ⟨u0,u1⟩ := c u (hc.2 _ _ _)
  obtain ⟨v0,v1⟩ := c v (hc.2 _ _ _)
  have un := mark_nn l sn u
  have ua := mul_le_mul u1 v0 (d.pos x₀ _ _ _) (by positivity)
  have va := mul_le_mul u0 v1 (d.pos x₀ _ _ _) (by norm_num)
  have mu : mark l s u + mark l s v ≤ 2 * ∑ i, pulse l s (t i) := mark_pair t l sn
  have mn : 0 ≤ ∑ i, pulse l s (t i) := sum_nonneg fun _ _ => pulse_nn l sn _
  constructor
  · refine (d.cost_prod x₀ (sm u) (sm v) 4 false).trans ?_
    rw [mul_assoc]
    linarith only [mul_le_mul u0 v0 (d.pos x₀ _ _ _) (by norm_num)]
  · refine (marked_product d x₀ (sm u) (sm v) 4).trans ?_
    unfold pair
    linarith only [ua,va,mu,mn]

end Sheet

end HD44.Six.Osc.Cubic.Observed.Canon
