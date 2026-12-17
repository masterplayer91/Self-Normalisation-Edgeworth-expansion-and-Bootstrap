import SelfNormalized.Section820OneBound
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

theorem spike_exception [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    {b₀ b s r G F:ℝ} {E:Set (Rows n p×Vec n)} {f:Rows n p→ℝ}
    (rp:0<r) (wt:weightClass ν B) (em:MeasurableSet E)
    (bad:((sample P n).prod (sample ν n)).real Eᶜ ≤ G*r^2)
    (ch:Charge (sample P n) f (F*r^2))
    (bound:∀x w,(x,w)∈E → (∀i,|w i|≤B) → refitDrop ν b₀ b s (x,w)≤f x):
    (sample P n).real (dropout ν b₀ b s r)≤(G+F)*r:=by
  let μ:=sample P n
  let ξ:=sample ν n
  let g:=fun x=>ξ.real (Prod.mk x ⁻¹' Eᶜ)
  have gm:Measurable g:=(measurable_measure_prodMk_left (ν:=ξ) em.compl).ennreal_toReal
  have gi:Integrable g μ:=(integrable_const (μ:=μ) (1:ℝ)).mono' gm.aestronglyMeasurable
    (ae_of_all μ fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤g x from measureReal_nonneg)]
      exact measureReal_le_one)
  have eq:(∫x,g x ∂μ)=(μ.prod ξ).real Eᶜ:=by
    unfold g Measure.real
    rw [Measure.prod_apply em.compl,integral_toReal (measurable_measure_prodMk_left (ν:=ξ) em.compl).aemeasurable
      (Filter.Eventually.of_forall fun _=>measure_lt_top _ _)]
  have cg:Charge μ g (G*r^2):=⟨gm,fun _=>measureReal_nonneg,gi,eq.le.trans bad⟩
  have hw:∀ᵐ w ∂ξ,∀i,|w i|≤B:=ae_all_iff.mpr fun i=>Section811.coord_ae wt.2.2 i
  have sub:dropout (n:=n) (p:=p) ν b₀ b s r ⊆ {x|r≤g x} ∪ {x|r≤f x}:=by
    intro x hx
    by_cases h:r≤f x
    · exact Or.inr h
    left
    have y:{w|r<refitDrop ν b₀ b s (x,w)} ≤ᵐ[ξ] (Prod.mk x ⁻¹' Eᶜ):=by
      filter_upwards [hw] with w v
      exact fun a z=>h (le_trans (le_of_lt a) (bound x w z v))
    exact (le_of_lt hx).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae y))
  refine (measureReal_mono sub).trans ((measureReal_union_le ..).trans
    ((add_le_add (cg.large rp) (ch.large rp)).trans_eq ?_))
  field_simp
  <;> ring

end OrdinaryWildThreeHalves.EvenFit.One
