import SelfNormalized.Section826WeightWidth
import SelfNormalized.Section826WeightShape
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


/-- A compactly localized moving rectangle satisfies the pointwise
scatter derivative criterion with exponent equal to the derivative order. -/
theorem WidthControl.localBand (h : WidthControl (scatterOrder p) D K O ψ χ)
    (wc : Continuous w) (wb : ∀ s, ‖w s‖ ≤ 1) (m n : ℕ) :
    LocalBand m (scatterOrder p) n (movingCost p (scatterOrder p) D)
      K (movingProfile ψ χ w) := by
  refine ⟨(h.continuous wc).measurable, ?_⟩
  intro s _
  have z (x) (hx : x ∉ K) : movingProfile ψ χ w (s,x) = 0 := by
    simp [movingProfile,h.zero _ hx]
  refine ⟨?_,z,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ K
    · exact (h.jet wb s hx).1.contDiffAt (h.opened.mem_nhds (h.sub hx))
    refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [h.compact.isClosed.isOpen_compl.mem_nhds (x:=x) hx] with y hy
    exact z y hy
  intro x hx
  have jet := (h.jet wb s hx).2
  refine ⟨?_, jet _ le_rfl⟩
  have lo := jet 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero,pow_zero,mul_one] at lo
  exact lo.trans (le_mul_of_one_le_right (movingCost_nn _ _ h.one)
    (one_le_pow₀ (by simp)))

theorem WidthControl.smoothBand (h : WidthControl (scatterOrder p) D K O ψ χ)
    (wc : Continuous w) (wb : ∀ s, ‖w s‖ ≤ 1) (m n : ℕ) :
    SmoothBand m (scatterOrder p) n (volume.real K * movingCost p (scatterOrder p) D)
      (movingProfile ψ χ w) :=
  localBand_smooth h.compact (h.localBand wc wb m n)

theorem WidthControl.smoothBand_of_le (h : WidthControl (scatterOrder p) D K O ψ χ)
    (wc : Continuous w) (wb : ∀ s, ‖w s‖ ≤ 1) (m n : ℕ)
    (cost : volume.real K * movingCost p (scatterOrder p) D ≤ H) :
    SmoothBand m (scatterOrder p) n H (movingProfile ψ χ w) := by
  obtain ⟨meas,b⟩ := h.smoothBand wc wb m n
  refine ⟨meas,?_⟩
  intro s hs
  obtain ⟨c,i,lo,hi⟩ := b s hs
  have u := mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ (1+‖s‖)^scatterOrder p)
  exact ⟨c,i,lo.trans u,hi.trans u⟩

/-- One spectral constant works uniformly across designs, smooth cutoffs,
width charts, and numerator multipliers obeying the common bounds. -/
theorem spectral_of_moving (p : ℕ) (ap : 0 < a) (hn : 0 ≤ H) (m : ℕ) :
    ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ, ∀ [NeZero n],
    ∀ {ψ : (degreeSlots p 2 → ℝ) → (degreeSlots p 1 → ℝ)}
      {χ : (degreeSlots p 2 → ℝ) → ℝ} {w : (degreeSlots p 1 → ℝ) → ℂ}
      {K O : Set (degreeSlots p 2 → ℝ)} {D : ℝ},
    WidthControl (scatterOrder p) D K O ψ χ → Continuous w → (∀ s, ‖w s‖ ≤ 1) →
    volume.real K * movingCost p (scatterOrder p) D ≤ H →
    spectralWeight volume a (m * firstOrder p (scatterOrder p)) n U
      (scatterWeight m n (movingProfile ψ χ w)) := by
  obtain ⟨U,up,wt⟩ := spectral_of_smoothBand p ap hn m (scatterOrder p)
  refine ⟨U,up,?_⟩
  intro n inst ψ χ w K O D h wc wb bound
  exact wt n _ (h.smoothBand_of_le wc wb m n bound)

#print axioms WidthControl.smoothBand
#print axioms spectral_of_moving

end SelfNormalized.TwoRunBounds
end
