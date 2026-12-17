import SelfNormalized.Section826WeightRect
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 180000
variable {n p m k : ℕ} {a H : ℝ}

open scoped ContDiff Topology
variable {ψ : (degreeSlots p 2 → ℝ) → (degreeSlots p 1 → ℝ)}
    {χ : (degreeSlots p 2 → ℝ) → ℝ} {w : (degreeSlots p 1 → ℝ) → ℂ}
    {K O : Set (degreeSlots p 2 → ℝ)} {D : ℝ}

theorem WidthControl.continuous (h : WidthControl n D K O ψ χ) (wc : Continuous w) :
    Continuous (movingProfile ψ χ w) := by
  rw [h.factor]
  let U := {z : RankPlane p | z.2 ∈ O}
  have op : IsOpen U := h.opened.preimage continuous_snd
  have c : ContinuousOn (fun z : RankPlane p => (χ z.2 : ℂ) * w z.1 *
      ∏ i, segmentProfile (z.1 i) (ψ z.2 i)) U := by
    have l := h.cutoff.continuousOn.comp continuous_snd.continuousOn (show MapsTo Prod.snd U O
      from fun _ ht => ht)
    refine ((Complex.continuous_ofReal.comp_continuousOn l).mul
      (wc.comp continuous_fst).continuousOn).mul (continuousOn_finset_prod
        (f:=fun i (z : RankPlane p) => segmentProfile (z.1 i) (ψ z.2 i)) Finset.univ ?_)
    intro i _
    have r := (h.width i).continuousOn.comp continuous_snd.continuousOn
      (show MapsTo Prod.snd U O from fun _ ht => ht)
    have a : ContinuousOn (fun z : RankPlane p => z.1 i) U := by fun_prop
    have b : ContinuousOn (fun z : RankPlane p => (z.1 i, ψ z.2 i)) U := a.prodMk r
    have hc := segmentProfile_continuous.comp_continuousOn b
    change ContinuousOn (fun z : RankPlane p => segmentProfile (z.1 i) (ψ z.2 i)) U at hc
    exact hc
  rw [continuous_iff_continuousAt]
  intro z
  by_cases mem : z.2 ∈ K
  · exact c.continuousAt (op.mem_nhds (show z ∈ U from h.sub mem))
  refine (show ContinuousAt (fun _ : RankPlane p => (0:ℂ)) z from continuousAt_const).congr ?_
  filter_upwards [(h.compact.isClosed.isOpen_compl.preimage
    (continuous_snd : Continuous (fun z : RankPlane p => z.2))).mem_nhds (x:=z) mem] with u hu
  simp [h.zero u.2 hu]


#print axioms WidthControl.continuous

end SelfNormalized.TwoRunBounds
end
