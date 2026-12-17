/-
  Row-quadratic prices for both deletion terms in InnerCuts.assemble.
  The Gaussian deletion and correlation costs transfer to the original
  unmarked set. A tail envelope bounds the remaining marked columns.
-/
import SelfNormalized.Section816InnerTails
import SelfNormalized.Section816Marked

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ} [NeZero n] [NeZero p] {ν : ProbabilityMeasure ℝ}
  {P : ProbabilityMeasure (Vec p)} {B C h M κ K M₆ s : ℝ}
  {x : Rows n p} {bad : Set (Vec n)} {env : Fin p → ℝ}

theorem inner_cutH_pos (hr : rate n p ≤ 1) : 0 < cutH n p := by
  have hn := NeZero.pos n
  have hD : 0 < logSize n p := zero_lt_one.trans_le (logSize_ge_one n p)
  have hrate : 0 < rate n p := by unfold rate; positivity
  have htr := (trunc_order_price hrate hr).1
  have : 0 < truncOrder (rate n p) := htr
  unfold cutH
  positivity

namespace InnerCuts

variable (R : InnerCuts ν B C h)

def extraCost (x : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ)
    (s s₁ E ω Cb : ℝ) (env : Fin p → ℝ) : ℝ :=
  max 0 (XDconst ν x R.cutoff (unmarkedSel R.cutoff x) A s s₁ E ω Cb B
      (R.originTail x s env) +
    ∑ j ∈ univ.filter (fun j => j ∉ unmarkedSel R.cutoff x), R.parentTail x s j)

/-- Explicit widths on the same weight event as the strip estimates. -/
theorem deletion_bounds (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) (hx : x ∈ R.gate n P)
    (hb : ∀ w ∉ bad, w ∈ R.good x) (hp : 0 < s) (hu : s ≤ C * Real.sqrt (logSize n p))
    (henv : MarkedTailEnvelope ν x (R.τ n p) s bad env) (he : ∀ j, 0 ≤ env j)
    (hr : rate n p ≤ 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (c₀ s₁ : ℝ) {E ω Cb : ℝ}
    (hE : 0 ≤ E) (hω : 0 ≤ ω) (hCb : 0 ≤ Cb) :
    let FXD := XDrq x c₀ (unmarkedSel R.cutoff x) A s E ω Cb
    let Fdel := delSumRQ x c₀ (R.originTail x s env)
    FXD.Good ν ∧ Fdel.Good ν ∧
    (∀ w ∉ bad,
      (blockXD ν (R.parent x) (kfSel c₀ R.cutoff x) A (unmarkedSel R.cutoff x) s s₁ E ω Cb w +
       extraDel ν c₀ (kfSel c₀ R.cutoff x) (resample (R.parent x) w) s) +
        XDfun ν R.cutoff x s w ≤ R.extraCost x A s s₁ E ω Cb env + FXD.eval w) ∧
    (∀ w ∉ bad, delW ν x c₀ s w ≤ Fdel.eval w) := by
  intro FXD Fdel
  have hcut := inner_cutH_pos hr
  have ht := R.origin_tail data hs hx hb hp hu henv
  have hq := R.originTail_nonneg x s he
  refine ⟨XDrq_good R.weights.1 x c₀ _ A s hE hω hCb hcut,
    delSumRQ_good R.weights.1 x c₀ _ hq hcut, ?_,
    fun _ hw => delW_le_rq ν x c₀ s ht hq hcut hw⟩
  intro w hw
  have hy := R.agree x
  have hd : ∀ j ∈ unmarkedSel R.cutoff x, 0 < ∑ i, dev x i j ^ 2 := by
    intro j hj
    simpa only [dev, hy j hj] using (R.column data hs hx j).2.1
  have hw' := R.fields data hs hx (hb w hw)
  have hqe : ∀ j ∈ unmarkedSel R.cutoff x, ∀ l ∈ unmarkedSel R.cutoff x,
      qEntry ν (resample x w) A s₁ j l ≤ qMaj ν x A s₁ B j l w := by
    intro j hj l hl
    apply qEntry_le_maj ν (NeZero.pos n) x w A s₁ hw'.1 j l (hd j hj) (hd l hl)
    · rw [hy.colA_eq hj]; exact hw'.2.1 j
    · rw [hy.colA_eq hl]; exact hw'.2.1 l
    · rw [hy.colA_eq hj]; exact hw'.2.2.1 j
    · rw [hy.colA_eq hl]; exact hw'.2.2.1 l
  have hblock := XD_le_rq ν x c₀ R.cutoff _ A s s₁ B hE hω hCb hcut ht hw hqe
  rw [hy.blockXD_eq] at hblock
  have hsur := extraDel_source_le ν x (R.parent x) c₀ R.cutoff s
    (R.parent_tail data hs hx hb hp hu) (R.parentTail_nonneg x s) hw
  unfold extraCost
  dsimp only [FXD]
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  linarith

/-- The exceptional events needed by the deletion and strip estimates can
be chosen independently of the tail level. Both draws use the same weight law. -/
theorem simultaneous_tails {H₀ : ℝ} (hH : 1 ≤ H₀)
    (data : dataClass6 P M κ K M₆) (hloss : M / H₀ ^ 2 ≤ 1 / 8)
    (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) :
    ∃ δ C' c : ℝ, 0 < δ ∧ 0 ≤ C' ∧ 0 < c ∧
      (sample P n).real (R.gate n P ∩ (Tail.dataBad P H₀)ᶜ)ᶜ ≤
        8 * DoubleWild.rateR n p + p * (6 * Real.exp (-(n : ℝ) * (1 / 8 : ℝ) ^ 2 /
          (16 * (H₀ ^ 2) ^ 2))) ∧
      ∀ x ∈ R.gate n P ∩ (Tail.dataBad P H₀)ᶜ,
        let failure := (R.good x)ᶜ ∪ Tail.bad B H₀ x
        (sample ν n).real failure ≤ 6 * DoubleWild.rateR n p + p * (4 * Real.exp (-(c * n))) ∧
        ∀ s H : ℝ, 1 ≤ s → H₀ ≤ H →
          (1 + s) * (2 / Real.sqrt n * (1 + Tail.inflated B H)) ≤ δ →
          Tail.cost C' s n * (1 + Tail.inflated B H ^ 3) ≤ 2 →
          MarkedTailEnvelope ν x (R.τ n p) s failure (Tail.envelope B C' s H x) ∧
          (∀ j, 0 ≤ Tail.envelope B C' s H x j) := by
  obtain ⟨δ, C', c, hδ, hc', hc, h⟩ := Tail.two_stage hH R.hB
  obtain ⟨hm, ht⟩ := h (n := n) P ν R.weights.1 data.1 hloss
  refine ⟨δ, C', c, hδ, hc', hc, ?_, ?_⟩
  · rw [Set.compl_inter, compl_compl]
    exact (measureReal_union_le _ _).trans (add_le_add (R.gate_price data hs) hm)
  · intro x hx failure
    obtain ⟨hw, he⟩ := ht x hx.2
    refine ⟨(measureReal_union_le _ _).trans (add_le_add (R.good_price data hs hx.1) hw), ?_⟩
    intro s H hso hH' hδ' hsmall
    refine ⟨fun w hw j hj => he (R.τ n p) s H hso hH' hδ' hsmall w
      (fun hw' => hw (Or.inr hw')) j hj, ?_⟩
    intro j
    have : 0 < s := by linarith
    unfold Tail.envelope
    positivity

end InnerCuts
end Section811
end OrdinaryWildThreeHalves
