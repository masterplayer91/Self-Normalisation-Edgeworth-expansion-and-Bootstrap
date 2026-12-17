import SelfNormalized.Section827PopMixTransfer
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

open Filter
open scoped Topology
variable [NeZero p] {d₀ x:Rows n p} {D H:ℝ} {k:ℕ}
  {χ:ScatterSpace p→ℝ} {w:NumSpace p→ℂ}

theorem shift_vanish {f:RankPlane p→ℂ} (hf:SmoothBand 4 k n H f) (d:ScatterSpace p)
    (van:∀s:NumSpace p,∀ᶠ v:ScatterSpace p in 𝓝 0, f (s,v+d)=0):
    (∫z,scatterWeight 4 n (shiftScatter d f) z*evenPolynomial 1 x z)=0:=by
  by_cases i:Integrable (fun z=>scatterWeight 4 n (shiftScatter d f) z*evenPolynomial 1 x z)
  · have hg:SmoothBand 4 k n H (fun _ :RankPlane p=>0):=by
      have hn:0≤H:=by
        have k:=(hf.2 0 (by simp)).2.2.1
        simpa using (integral_nonneg (fun _=>norm_nonneg _)).trans k
      refine ⟨measurable_const,fun s _=>⟨contDiff_const,?_,?_,?_⟩⟩
      · intro j _;simp;exact integrable_zero ..
      · simp;positivity
      simp;positivity
    rw [same_integral (shift_smooth hf d) hg van x i (by simp [scatterWeight,scatterTransform])]
    simp [scatterWeight,scatterTransform]
  exact integral_undef i

theorem jet_vanish
    (cut:∀v,D<‖v‖ → χ v=0)
    (hf:SmoothBand 4 k n H (boxProfile w χ (chartWidth d₀ a)))
    (far:D<‖shift d₀ x‖):
    (∫z,translate (center d₀) (jetBand w χ d₀ (a,0)) z*(scatterPhase z x*evenPolynomial 1 x z))=0:=by
  simp only [jetBand,add_zero,scatter_product,←shift_weight]
  refine shift_vanish hf (shift d₀ x) ?_
  intro s
  have c:Continuous (fun v:ScatterSpace p=>‖v+shift d₀ x‖):=by fun_prop
  filter_upwards [(c.tendsto 0).eventually (lt_mem_nhds (by simpa using far))] with v hv
  simp [boxProfile,cut _ hv]

#print axioms jet_vanish
end SelfNormalized.TwoRunBounds.Pop
end
