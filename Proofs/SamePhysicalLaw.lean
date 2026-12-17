import PhysicalCapDamping
section
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CapFourier
open SelfNormalized.ProjectionDisk SelfNormalized.ShiftedInversion

theorem sampleCap_eq_cappedObservation {n p k : ℕ} (J : Finset (Fin p))
    (D E F : Fin k → Fin p → ℝ) (τ b : ℝ) (hb : 0 < b) (t : Vec k)
    (χ : ℝ → ℝ) (off : ∀ y, y ∉ Set.Icc (-2:ℝ) 2 → χ y = 0) :
    @sampleCap n p k J D E F t τ b χ =
      cappedObservation (physicalBase J D E τ) (fun x j => realMarkTotal J (F j) τ x)
        t b (fun v => χ (v/b)) := by
  have curvature (v : ℝ) : χ (v/b)*root0 v = realCurvatureCap b (fun w => χ (w/b)) v := by
    unfold realCurvatureCap
    by_cases h : |v| ≤ 2*b
    · simp only [if_pos h,root0]
    · have out : v/b ∉ Set.Icc (-2:ℝ) 2 := by
        intro mem
        have a : |v/b| ≤ 2 := abs_le.mpr mem
        rw [abs_div,abs_of_pos hb] at a
        exact h ((div_le_iff₀ hb).mp a)
      simp [h,off _ out]
  have phi (u v : Fin p → ℝ) (x : Vec p) : cutPhase J τ u v x =
    realLinear J u τ x + realSquares J v τ x := by simp [cutPhase,realLinear,realSquares,Finset.sum_add_distrib]
  have base (x : Fin n → Vec p) (j : Fin k) :
      markedSample J τ (D j) (E j) x = physicalBase J D E τ x j := by
    simp only [markedSample,phi,Finset.sum_add_distrib,physicalBase]
  have scat (x : Fin n → Vec p) (j : Fin k) :
      markedSample J τ 0 (F j) x = realMarkTotal J (F j) τ x := by
    simp only [markedSample,phi,realLinear,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
      zero_add,realMarkTotal]
  funext x j
  simp only [sampleCap,base,scat,curvature,cappedObservation]

/-- The law in the exterior plateau and the law in the local marked Taylor
calculation are literally the same pushforward. The signed law can use any
finite polynomial. The only remaining local input is the error of the marked
Taylor integral against the corresponding contour coefficient. -/
theorem sampleCap_local_comparison {p k n : ℕ} (P : RowLaw p) (J : Finset (Fin p))
    (D E F : Fin k → Fin p → ℝ) (τ : ℝ) (t a ξ : Vec k) {u : ℝ}
    (hu : 0 < u) (uh : 2*u ≤ 1) (χ : ℝ → ℝ) (mχ : Measurable χ)
    (off : ∀ y, y ∉ Set.Icc (-2:ℝ) 2 → χ y = 0) (S : Measure (Vec k))
    (w : Vec k → ℝ) (Q : ℂ) (δ ψ : ℝ) :
    let μ := Measure.pi (fun _ : Fin n => (P:Measure (Vec p)))
    let V := fun (x:Fin n → Vec p) i => realMarkTotal J (F i) τ x
    let κ := fun v => χ (v/u)
    let z := contour a ξ
    let b := contractedSource z D
    let e := contractedSource z E
    let factor := Complex.exp (gaussianQuadratic P J b n/2)
    let I := ∫ x, Complex.exp (tiltPhase P J b e τ x) *
      physicalCap (fun j => z j*(t j:ℂ)) u κ (V x) ∂μ
    ‖I-Q‖ ≤ δ → ‖factor*Q - transform S w id a ξ‖ ≤ ψ →
      ‖transform (μ.map (sampleCap J D E F t τ u χ)) (fun _ => 1) id a ξ -
        transform S w id a ξ‖ ≤ ‖factor‖*δ + ψ := by
  intro μ V κ z b e factor I h1 h2
  have mκ : Measurable κ := mχ.comp (measurable_id.div_const _)
  rw [sampleCap_eq_cappedObservation J D E F τ u hu t χ off,
    capped_array_transform P J D E F τ t a ξ uh κ mκ]
  change ‖factor*I-transform S w id a ξ‖≤_
  rw [show factor*I-transform S w id a ξ =
    factor*(I-Q)+(factor*Q-transform S w id a ξ) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul];exact add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
end SelfNormalized.CutProjection
end
end
