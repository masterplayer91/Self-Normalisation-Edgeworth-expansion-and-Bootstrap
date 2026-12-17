import Wild45.Draw
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

section
variable {ι : Type} {Ω : ι → Type} [∀ i,MeasurableSpace (Ω i)] {l : Filter ι}
  {μ : ∀ i,Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

theorem prob_sub (μ : ∀ i,Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (P Q : ∀ i,Ω i → Prop)
    (e : ∀ᶠ z in chance l μ, P z.1 z.2 → Q z.1 z.2)
    (h : Tendsto (fun i => (μ i).real {w | P i w}) l (𝓝 t)) (at' : a < t) :
    ∀ᶠ i in l, a < (μ i).real {w | Q i w} := by
  have j := h.sub (chance_bad e)
  rw [sub_zero] at j
  filter_upwards [j.eventually (lt_mem_nhds at')] with i hi
  apply lt_of_lt_of_le hi
  apply sub_le_iff_le_add.mpr
  apply le_trans _ (measureReal_union_le _ _)
  exact measureReal_mono fun w hw => or_iff_not_imp_left.mpr (fun hq k => hq (k hw))

theorem prob_sup (μ : ∀ i,Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (P Q : ∀ i,Ω i → Prop)
    (e : ∀ᶠ z in chance l μ, P z.1 z.2 → Q z.1 z.2)
    (h : Tendsto (fun i => (μ i).real {w | Q i w}) l (𝓝 t)) (ta : t < a) :
    ∀ᶠ i in l, (μ i).real {w | P i w} < a := by
  have j := h.add (chance_bad e)
  rw [add_zero] at j
  filter_upwards [j.eventually (gt_mem_nhds ta)] with i hi
  apply lt_of_le_of_lt _ hi
  apply le_trans _ (measureReal_union_le _ _)
  exact measureReal_mono fun w hw => or_iff_not_imp_left.mpr (fun hq k => hq (k hw))

theorem moving (μ : ∀ i,Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (P : ∀ i,Ω i → Prop) (X Y : ∀ i,Ω i → ℝ) (g : ℝ → ℝ)
    (gc : ContinuousAt g t)
    (cdf : ∀ᶠ x in 𝓝 t, Tendsto (fun i => (μ i).real {w | X i w ≤ x}) l (𝓝 (g x)))
    (cut : Tendsto (fun z => Y z.1 z.2) (chance l μ) (𝓝 t))
    (agree : ∀ᶠ z in chance l μ, P z.1 z.2 ↔ X z.1 z.2 ≤ Y z.1 z.2) :
    Tendsto (fun i => (μ i).real {w | P i w}) l (𝓝 (g t)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,bl,hb,cb⟩ := (Eventually.and (show ∀ᶠ b in 𝓝[<] t, b < t from self_mem_nhdsWithin)
      ((cdf.and (gc.tendsto.eventually (lt_mem_nhds ha))).filter_mono nhdsWithin_le_nhds)).exists
    refine prob_sub μ (fun i w => X i w ≤ b) P ?_ hb cb
    filter_upwards [agree,cut.eventually (lt_mem_nhds bl)] with z e h
    exact fun p => e.mpr (p.trans h.le)
  · intro a ha
    obtain ⟨b,bl,hb,cb⟩ := (Eventually.and (show ∀ᶠ b in 𝓝[>] t, t < b from self_mem_nhdsWithin)
      ((cdf.and (gc.tendsto.eventually (gt_mem_nhds ha))).filter_mono nhdsWithin_le_nhds)).exists
    refine prob_sup μ P (fun i w => X i w ≤ b) ?_ hb cb
    filter_upwards [agree,cut.eventually (gt_mem_nhds bl)] with z e h
    exact fun p => (e.mp p).trans h.le
end

end Wild45
