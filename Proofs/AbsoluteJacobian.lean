import ShapeDeterminant
open MeasureTheory Real Set Finset Filter
open scoped ContDiff Topology NNReal
noncomputable section
namespace SelfNormalized.ShapeInverse
variable {E S:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem abs_smooth_jet {r:ℕ}(f:S→ℝ)(fd:ContDiff ℝ r f)(nz:∀s,f s≠0):
    ContDiff ℝ r (fun s=>|f s|) ∧
    ∀s (j:ℕ),‖iteratedFDeriv ℝ j (fun t=>|f t|) s‖=‖iteratedFDeriv ℝ j f s‖:=by
  have chooseSign(s:S):∃R:S→ℝ,(R=f ∨ R=(-f)) ∧ (fun t=>|f t|)=ᶠ[𝓝 s] R:=by
    rcases lt_or_gt_of_ne (nz s) with h|h
    · refine ⟨-f,Or.inr rfl,?_⟩
      filter_upwards [fd.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with t ht
      exact abs_of_neg ht
    · refine ⟨f,Or.inl rfl,?_⟩
      filter_upwards [fd.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)] with t ht
      exact abs_of_pos ht
  constructor
  · apply contDiff_iff_contDiffAt.mpr;intro s
    obtain ⟨g,h,eqn⟩:=chooseSign s
    rcases h with rfl|rfl
    · exact fd.contDiffAt.congr_of_eventuallyEq eqn
    · exact fd.neg.contDiffAt.congr_of_eventuallyEq eqn
  · intro s j
    obtain ⟨g,h,eqn⟩:=chooseSign s
    have eqd:iteratedFDeriv ℝ j (fun t=>|f t|) s=iteratedFDeriv ℝ j g s:=by
      simpa only [iteratedFDerivWithin_univ] using
        ((eqn.filter_mono (nhdsWithin_le_nhds (s:=univ) (a:=s))).iteratedFDerivWithin_eq (𝕜:=ℝ) eqn.eq_of_nhds j)
    rw [eqd]
    rcases h with rfl|rfl
    · rfl
    · rw [iteratedFDeriv_neg_apply,norm_neg]

/-- The Jacobian of a smooth family of invertible charts automatically
inherits finite-order spatial-shift bounds from its matrix derivative
field. The bounds do not depend on a lower bound for its determinant. -/
theorem abs_jacobian {r:ℕ}(U D:ℝ)(Up:0≤U)(Dp:0≤D):
    ∃N:ℝ,0≤N ∧ ∀(A:S→(E→L[ℝ]E)),ContDiff ℝ r A → (∀s,(A s).det≠0) →
      ContDiff ℝ r (fun s=>|(A s).det|) ∧
      ∀s,‖A s‖≤U → (∀i:ℕ, 1 ≤ i → i ≤ r → ‖iteratedFDeriv ℝ i A s‖≤D^i) →
      ∀j:ℕ,j≤r → ‖iteratedFDeriv ℝ j (fun x=>|(A x).det|) s‖≤N:=by
  obtain ⟨N,N0,jets⟩:=det_comp_jet (E:=E) (S:=S) (r:=r) U D Up Dp
  refine ⟨N,N0,?_⟩
  intro A Ad nz
  have abs:=abs_smooth_jet (fun x=>(A x).det) ((det_smooth (E:=E) r).comp Ad) nz
  refine ⟨abs.1,?_⟩
  intro s au dj j jr
  rw [abs.2 s j];exact jets A Ad s au dj j jr
end SelfNormalized.ShapeInverse
