import SelfNormalized.Section826NoiseBase
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal FourierTransform RealInnerProductSpace
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.EmpiricalOrdinary SelfNormalized.OrdinaryCLT
set_option maxHeartbeats 1200000
variable {p n : ℕ}

variable {ι : Type} [Fintype ι]

/-- Reindex the coordinates and change from the sup norm to the Euclidean
norm, preserving product Lebesgue measure. -/
def noiseCoordinates (ι : Type) [Fintype ι] :
    (ι → ℝ) ≃ᵐ EV (Fintype.card ι) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) (Fintype.equivFin ι).symm).symm.trans
    (EuclideanSpace.measurableEquiv (Fin (Fintype.card ι))).symm

theorem noiseCoordinates_apply (x : ι → ℝ) (i : Fin (Fintype.card ι)) :
    noiseCoordinates ι x i = x ((Fintype.equivFin ι).symm i) := rfl

theorem noiseCoordinates_cont (ι : Type) [Fintype ι] : Continuous (noiseCoordinates ι) := by
  have c : Continuous (fun x : ι → ℝ => fun i => x ((Fintype.equivFin ι).symm i)) :=
    continuous_pi fun _ => continuous_apply _
  exact (PiLp.continuous_equiv_symm 2 (fun _ : Fin (Fintype.card ι) => ℝ)).comp c

theorem noiseCoordinates_volume (ι : Type) [Fintype ι] :
    MeasurePreserving (noiseCoordinates ι) volume volume :=
  (MeasurePreserving.symm _ (EuclideanSpace.volume_preserving_measurableEquiv
    (Fin (Fintype.card ι)))).comp (MeasurePreserving.symm _
      (volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) (Fintype.equivFin ι).symm))

theorem noiseCoordinates_norm (x : ι → ℝ) : ‖x‖ ≤ ‖noiseCoordinates ι x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h := PiLp.norm_apply_le (noiseCoordinates ι x) (Fintype.equivFin ι i)
  simpa only [noiseCoordinates_apply, Equiv.symm_apply_apply] using h

theorem noiseCoordinates_wave (s y : ι → ℝ) :
    wave (noiseCoordinates ι s) (noiseCoordinates ι y) =
      Complex.exp (((∑ j, s j * y j : ℝ) : ℂ) * Complex.I) := by
  have pair : ⟪noiseCoordinates ι s, noiseCoordinates ι y⟫ = ∑ j, s j * y j := by
    rw [real_inner_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, noiseCoordinates_apply]
    exact (Fintype.equivFin ι).symm.sum_comp (fun j => s j * y j)
  rw [wave, pair]

#print axioms noiseCoordinates_volume
#print axioms noiseCoordinates_wave
end SelfNormalized.TwoRunBounds
end
