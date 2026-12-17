import SelfNormalized.Section834Price
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

open OrdinaryWildThreeHalves.AdaptiveSieve
open OrdinaryWildThreeHalves.AdaptiveSieve.Gate

variable {L F N G H Z P C : ℝ} {d : Fin p → ℝ} {J : Finset (Fin p)}

def jointCost (K P L C : ℝ) := (wConst K L + price P L)*C

/-- Simultaneous width and frequency bounds for a locally admitted
intersection. No condition requiring every retained column to pass at
the largest order is made here. -/
theorem pass (an : 0 ≤ K) (pn : 0 ≤ P) (ln : 0 ≤ L) (np : 0 < N)
    (fn : 0 ≤ F) (gn : 0 ≤ G) (hn : 0 ≤ H) (zn : 0 ≤ Z) (dn : 1 ≤ D)
    (budget : D^3*F/N^2+D^2*G+D*H+D^2*Z ≤ C*(1+J.card)*(∑ j ∈ J, d j))
    (ok : admissible (schedule (16*jointCost K P L C) 10) d J) :
    let k : ℝ := J.card
    let V := L*(1+k)*√D
    let W := width k K V F N G H
    let Q := fee k P V F N Z
    W+Q ≤ jointCost K P L C*(1+k)^9*(∑ j ∈ J, d j) ∧
    W ≤ 1/16 ∧ Q ≤ 1/16 := by
  intro k V W Q
  have kn : 0 ≤ k := Nat.cast_nonneg _
  have dr : 0 ≤ D := zero_le_one.trans dn
  have wn : 0 ≤ W := by unfold W width;positivity
  have qn : 0 ≤ Q := by unfold Q fee V;positivity
  have w := width_bound kn an ln fn gn hn dn (N:=N)
  have q := fee_ceiling pn kn np fn zn dn ln (V:=V) (by unfold V;positivity) le_rfl
  let E := D^3*F/N^2+D^2*G+D*H+D^2*Z
  have w₁ : D^3*F/N^2+D^2*G+D*H ≤ E := le_add_of_nonneg_right (by positivity)
  have q₁ : D^3*F/N^2+D^2*Z ≤ E :=
    add_le_add ((le_add_of_nonneg_right (show 0 ≤ D^2*G by positivity)).trans
      (le_add_of_nonneg_right (show 0 ≤ D*H by positivity))) le_rfl
  have both : W+Q ≤ jointCost K P L C*(1+k)^9*(∑ j ∈ J, d j) := by
    have w₂ := w.trans (mul_le_mul_of_nonneg_left (w₁.trans budget) (by unfold wConst;positivity))
    have q₂ := q.trans (mul_le_mul_of_nonneg_left (q₁.trans budget) (by unfold price;positivity))
    exact (add_le_add w₂ q₂).trans_eq (by unfold jointCost k;ring)
  have s := sum_le_sum (s:=J) (fun j hj => ok j hj)
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at s
  change 16*jointCost K P L C*(1+k)^10*(∑ j ∈ J, d j) ≤ k at s
  have a : 16*(1+k)*(W+Q) ≤ k := by
    refine (mul_le_mul_of_nonneg_left both (by positivity : 0 ≤ 16*(1+k))).trans ?_
    exact le_trans (b:=16*jointCost K P L C*(1+k)^10*(∑ j ∈ J, d j)) (le_of_eq (by ring)) s
  have out : W+Q ≤ 1/16 := by
    apply le_of_mul_le_mul_left _ (show 0 < 16*(1+k) by positivity)
    exact a.trans (by linarith)
  exact ⟨both,(le_add_of_nonneg_right qn).trans out,(le_add_of_nonneg_left wn).trans out⟩
#print axioms pass
end OrdinaryWildThreeHalves.Calibration.Endpoints
