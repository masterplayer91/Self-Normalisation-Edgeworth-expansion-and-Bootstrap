import SelfNormalized.Section826WeightRect
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open scoped ContDiff Topology
variable {ψ : (degreeSlots p 2 → ℝ) → (degreeSlots p 1 → ℝ)}
    {χ : (degreeSlots p 2 → ℝ) → ℝ} {w : (degreeSlots p 1 → ℝ) → ℂ}
    {K O : Set (degreeSlots p 2 → ℝ)} {D : ℝ}

def movingCost (p n : ℕ) (D : ℝ) :=
  2^n * (2^n * D * 1) * (2^n * segmentCost n D)^Fintype.card (degreeSlots p 1)

theorem movingCost_nn (p n : ℕ) (d : 1 ≤ D) : 0 ≤ movingCost p n D := by
  have dn := zero_le_one.trans d
  unfold movingCost segmentCost
  positivity

theorem WidthControl.jet (h : WidthControl n D K O ψ χ) (wb : ∀ s, ‖w s‖ ≤ 1)
    (s : degreeSlots p 1 → ℝ) {x : degreeSlots p 2 → ℝ} (hx : x ∈ K) :
    JetBound O x n (1+‖s‖) (movingCost p n D) (fun y => movingProfile ψ χ w (s,y)) := by
  have dn := zero_le_one.trans h.one
  have wa : 1 ≤ 1+‖s‖ := le_add_of_nonneg_right (norm_nonneg _)
  have ch : JetBound O x n (1+‖s‖) D (fun y => (χ y : ℂ)) := by
    refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn h.cutoff, ?_⟩
    intro j hj
    have t := h.cutoff.contDiffAt (h.opened.mem_nhds (h.sub hx))
    refine le_trans (Complex.ofRealLI.norm_iteratedFDeriv_comp_left t
      (i:=j) (by exact_mod_cast hj)).le ?_
    exact (h.cutBound x hx j hj).trans (le_mul_of_one_le_right dn (one_le_pow₀ wa))
  have l := ch.mul (JetBound.const wa (wb s)) h.opened (h.sub hx) wa dn zero_le_one
  have b (i) : JetBound O x n (1+‖s‖) (segmentCost n D)
      (fun y => segmentProfile (s i) (ψ y i)) :=
    segment_jet h.opened (h.sub hx) h.one
      (by rw [← Real.norm_eq_abs]; exact add_le_add le_rfl (norm_le_pi_norm s i))
      (h.width i) (h.widthBound x hx i)
  have bn : 0 ≤ segmentCost n D := by unfold segmentCost; positivity
  have r := jetBound_prod h.opened (h.sub hx) wa bn Finset.univ _ b
  rw [h.factor]
  have q := l.mul r h.opened (h.sub hx) wa (by positivity) (by positivity)
  simpa only [Finset.card_univ, movingCost] using q

#print axioms WidthControl.jet


end SelfNormalized.TwoRunBounds
end
