import EndpointRetained

/-! Fixed-dimensional endpoint reduction. To check which results remain open,
inspect the two propositions in the signature below, then use #print axioms.
An axiom check cannot discharge an explicit hypothesis. -/
noncomputable section
namespace SelfNormalized.Manuscript
open Specification Experiments FixedEndpoint
open scoped BigOperators Matrix

/-- The log-free conclusion under two local analytic estimates.
Both estimates are explicit hypotheses, not installed as axioms. -/
theorem corollary_2_6_log_free_of_local_estimates (s p : ℕ) (ss : 2 ≤ s) (hp : 0 < p)
    {δ M κ K b ρ : ℝ} (dp : 0 < δ) (d1 : δ ≤ 1) (m0 : 0 ≤ M)
    (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (gaussian : GaussianEstimate p s (s+1+δ) M κ K)
    (mixed : ∃ d : ℝ → ℝ, Measurable d ∧ (∀ t, 1/2 ≤ t → d t = Real.sqrt t) ∧
      SafeMixedEstimate d p s (s+1+δ) M κ K b ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → projectedGap P p b ρ →
    ∀ B, isRectangle B →
    |rectangleMass P n B - expansion P A B s n| ≤ C / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  obtain ⟨d,md,hd,hm⟩ := mixed
  have q3 : 3 ≤ (s:ℝ)+1+δ := by linarith [show (2:ℝ) ≤ s by exact_mod_cast ss]
  exact corollary_2_6_log_free_of_rows s p ss hp dp d1 m0 kp Kp bp r0 r1
    (initial_of_gaussian gaussian) (mixed_of_safe q3 m0 md hd hm)

end SelfNormalized.Manuscript
end

#check SelfNormalized.Manuscript.corollary_2_6_log_free_of_local_estimates
#print SelfNormalized.FixedEndpoint.GaussianEstimate
#print SelfNormalized.FixedEndpoint.SafeMixedEstimate
#print SelfNormalized.FixedEndpoint.RowsEstimate
#print SelfNormalized.FixedEndpoint.RetainedEstimate
#print axioms SelfNormalized.FixedEndpoint.safe_of_retained
#print axioms SelfNormalized.Manuscript.corollary_2_6_log_free_of_local_estimates

open Lean in
run_cmd
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (nm, ci) =>
    if (Name.isPrefixOf `SelfNormalized.FixedEndpoint nm) ||
        nm == `SelfNormalized.Manuscript.corollary_2_6_log_free_of_rows ||
        nm == `SelfNormalized.Manuscript.corollary_2_6_log_free_of_local_estimates then
      match ci with
      | .thmInfo _ => some nm
      | _ => none
    else none
  let (_, report) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in report.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom dependency {ax}"
  logInfo m!"Dependency audit passed for {names.length} theorem declarations. The two analytic premises remain explicit."
