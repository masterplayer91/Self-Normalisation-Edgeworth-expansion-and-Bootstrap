import LiteralWickMass
section
noncomputable section
open MeasureTheory Complex ProbabilityTheory
open scoped BigOperators
namespace SelfNormalized.OperatorCylinder
open SelfNormalized.GaussianSymbols SelfNormalized.Specification SelfNormalized.ShiftedInversion
open SelfNormalized.ProjectedSandwich SelfNormalized.ProjectionDisk SelfNormalized.WildFourier

/-- Only the signed Gaussian side can replace mixed by closed endpoints.
The physical sample in the inversion theorem retains its specified endpoints. -/
theorem mixed_factor_integral {k} (A:Matrix (Fin k) (Fin k) ℝ) (diag:∀j,(A*A.transpose) j j=1)
    (u:Fin k→Bool) (t:Vec k) (g:Vec k→ℝ) :
    (∫x in event u t,g x ∂factorLaw A)= ∫x in faceSet Finset.univ (1:Vec k) t,g x ∂factorLaw A := by
  apply setIntegral_congr_set
  have ne (i:Fin k) : ∀ᵐ x:Vec k ∂factorLaw A,x i≠t i := by
    apply ae_iff.mpr
    have law:=factorLaw_marginal A diag i
    have cut:=congrArg (fun M : Measure ℝ=>M {t i}) law
    dsimp only at cut
    rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _)] at cut
    have no:(gaussianReal 0 1) {t i}=0:=gaussianReal_absolutelyContinuous 0 (by norm_num) (measure_singleton _ )
    simpa [Set.preimage,Set.mem_singleton_iff,no] using cut
  filter_upwards [ae_all_iff.mpr ne] with x hx
  apply propext
  change (∀i,face (u i) (t i) (x i)) ↔ ∀ i∈Finset.univ,t i≤(1:Vec k) i*x i
  simp only [Finset.mem_univ,true_implies,Pi.one_apply,one_mul]
  apply forall_congr';intro i;cases h:u i
  · rfl
  · exact ⟨le_of_lt,fun h=>lt_of_le_of_ne h (Ne.symm (hx i))⟩

theorem canonical_mixed_orthant {k} (A B H:Matrix (Fin k) (Fin k) ℝ) (ba:B*A=1) (ab:A*B=1)
    (diag:∀j,(A*A.transpose) j j=1) (hH:H*(A*A.transpose)=1) {l:ℝ} (hl:0<l)
    (lo:∀x:Vec k,l*qsize x≤GaussianOrthant.bil H x x) (u:Fin k→Bool) (t:Vec k) (C:Terms k) :
    (∫y in event u t,canonicalDensity B (1:Vec k) t C y ∂factorLaw A) =
      (C.map (fun e=>e.1*evalWord (gaussianBoundary A (faceSet Finset.univ (1:Vec k) t)) e.2 0)).sum := by
  rw [mixed_factor_integral A diag]
  exact (canonical_orthant A B H ba ab hH hl lo _ _ _ (by simp) C).symm
end SelfNormalized.OperatorCylinder
end
end
