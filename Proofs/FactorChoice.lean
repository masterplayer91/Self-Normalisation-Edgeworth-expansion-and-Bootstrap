import EdgePolynomialDensity
import PopulationInterpretation
noncomputable section
namespace SelfNormalized.Manuscript
open MeasureTheory Specification Experiments RowCoefficient Real GrowingGaussian OperatorCylinder CutProjection
open scoped BigOperators Matrix

/-- Both the Gaussian rectangle law and every finite signed coefficient depend
on the correlation alone, irrespective of the chosen square factor. -/
theorem factor_choice {p} (P:RowLaw p) (A G:Matrix (Fin p) (Fin p) ℝ) {κ K:ℝ} (kp:0<κ)(Kp:0<K)
    (std:standardRows P)(sp:spectralBounds P κ K)(fa:∀i j,(∑l,A i l*A j l)=correl P i j)
    (fg:∀i j,(∑l,G i l*G j l)=correl P i j):
    ProjectedSandwich.factorLaw A=ProjectedSandwich.factorLaw G ∧
    ∀B:Set (Vec p),MeasurableSet B→∀s j n:ℕ,
      signedCoefficient P A B s j=signedCoefficient P G B s j ∧ expansion P A B s n=expansion P G B s n:=by
  let R:=A*A.transpose
  have same:R=G*G.transpose:=by ext i j;exact (fa i j).trans (fg i j).symm
  obtain ⟨iv,sy,lo,_,_⟩:=population_precision P A kp Kp std sp fa
  have iv':R⁻¹*(G*G.transpose)=1:=by rw [←same];exact iv
  have law:ProjectedSandwich.factorLaw A=ProjectedSandwich.factorLaw G:=
    (factor_eq_kernel A R⁻¹ iv (inv_pos.mpr Kp) lo).trans (factor_eq_kernel G R⁻¹ iv' (inv_pos.mpr Kp) lo).symm
  refine ⟨law,?_⟩
  intro B m s j n
  have z:(0:Params p)∈box p:=Metric.mem_ball_self (by norm_num)
  have word(w:List (Slot p)):evalWord (gaussianBoundary A B) w 0=evalWord (gaussianBoundary G B) w 0:=
    (boundary_word_integral A R⁻¹ iv (inv_pos.mpr Kp) lo w z m).2.trans (boundary_word_integral G R⁻¹ iv' (inv_pos.mpr Kp) lo w z m).2.symm
  have coeff (k:ℕ):signedCoefficient P A B s k=signedCoefficient P G B s k:=by simp only [signedCoefficient,word]
  exact ⟨coeff j,by simp only [expansion,coeff,show gaussianBoundary A B 0=gaussianBoundary G B 0 from word []]⟩
end SelfNormalized.Manuscript
#print axioms SelfNormalized.Manuscript.factor_choice
