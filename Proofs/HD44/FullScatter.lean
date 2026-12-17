import HD44.FreezeScatter
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {l : Labels ι p} {hw : Weight ν} {b : Base ι} {a : Tensor ι n}
  {Ω : Type} [MeasurableSpace Ω] {X : Ω → Vec n}

def restricted (Y : Rows n p) (l : Labels ι p) (B : ℝ) (r t : ι → ℝ)
    (u : Vec n) : Vec n → ℂ :=
  (chart Y l B).indicator (signal Y l r t u)

theorem restricted_meas (Y : Rows n p) (l : Labels ι p) (B : ℝ)
    (r t : ι → ℝ) (u : Vec n) : Measurable (restricted Y l B r t u) :=
  (signal_meas Y l r t u).indicator (chart_meas Y l B)

theorem restricted_bound (bp : 0 ≤ B) (Y : Rows n p) (l : Labels ι p)
    (r t : ι → ℝ) (u v : Vec n) :
    ‖restricted Y l B r t u v‖ ≤ withinCost B r := by
  unfold restricted
  by_cases h : v ∈ chart Y l B
  · rw [Set.indicator_of_mem h]
    exact bound_exp bp (show within B (realized Y l v) from h) r _
  · rw [Set.indicator_of_not_mem h]
    exact norm_zero.trans_le (exp_pos _).le

/-- Integrate the frozen estimate and pay once for the complement of the chart. -/
theorem unfreeze (hv : ν = W₁ ∨ ν = W₂) (bp : 0 ≤ B)
    (dec : Decay ν hw α Y l r t u (B+128) L) :
    ‖∫ z,restricted Y l B r t u z ∂rows ν hw α‖ ≤
      exp (-L) + (rows ν hw α).real (chart Y l B)ᶜ * withinCost (B+256) r := by
  obtain ⟨S,sel,unif⟩ := dec
  let Q := rows ν hw α
  let U := chart Y l B
  let g := resampled Y l S B r t u
  let f := restricted Y l B r t u
  let φ := fun x : Vec n × Vec n => splice S x.1 x.2
  have mp : MeasurePreserving φ (Q.prod Q) Q := splice_mp _ S
  have m : Measurable f := restricted_meas _ _ _ _ _ _
  have h : (∫ x,f x ∂Q) = ∫ z, f (φ z) ∂Q.prod Q := by
    have eq := integral_map (μ:=Q.prod Q) mp.measurable.aemeasurable m.aestronglyMeasurable
    rwa [mp.map_eq] at eq
  have fi : Integrable (fun z => f (φ z)) (Q.prod Q) :=
    complex_bdd (m.comp mp.measurable) (fun z => restricted_bound bp Y l r t u (φ z))
  have gi : Integrable g (Q.prod Q) :=
    complex_bdd (resampled_meas _ _ _ _ _ _ _) (resampled_bdd bp sel r t u)
  have eq : ∀ᵐ z ∂Q.prod Q, z ∈ φ ⁻¹' U → f (φ z) = g z := by
    have ok : ∀ᵐ z ∂Q.prod Q, ∀ i, |z.2 i| ≤ 4 :=
      Measure.quasiMeasurePreserving_snd.ae (supported hw hv α)
    filter_upwards [ok] with z hz
    intro c
    have good : z.1 ∈ freeChart Y l S B := chart_base sel hz c
    change φ z ∈ chart Y l B at c
    unfold f restricted g resampled
    rw [Set.indicator_of_mem c,if_pos good,clip_id hz]
  have zero : ∀ z, z ∉ φ ⁻¹' U → f (φ z) = 0 :=
    fun z e => Set.indicator_of_not_mem (show φ z ∉ U from e) _
  have um : MeasurableSet U := chart_meas _ _ _
  have main := pay_exception (Q.prod Q) (fun z => f (φ z)) g (φ ⁻¹' U)
    (um.preimage mp.measurable) fi gi (resampled_bdd bp sel r t u) eq zero
  have exc : (Q.prod Q).real (φ ⁻¹' U)ᶜ = Q.real Uᶜ := by
    rw [←Set.preimage_compl,Measure.real,mp.measure_preimage um.compl.nullMeasurableSet];rfl
  rw [exc,← h] at main
  exact main.trans (add_le_add (averaged hv bp sel unif) le_rfl)

end Cubic
end Uniform
end HD44.Six
