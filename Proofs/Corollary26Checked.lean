import Corollary26Dilation
import BlockPath

/-! Entry point. The two higher-order hypotheses below are still open.
The order-two result has no such hypotheses. -/
noncomputable section
namespace SelfNormalized.Manuscript
open Specification Experiments FixedEndpoint Filter
open scoped BigOperators Matrix

theorem corollary_2_6_log_free_of_pointwise_and_retained (s p : ℕ) (ss : 2 ≤ s) (hp : 0 < p)
    {δ M κ K b ρ : ℝ} (dp : 0 < δ) (d1 : δ ≤ 1) (m0 : 0 ≤ M)
    (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (pointwise : 3 ≤ s → Block.Pointwise p s κ K)
    (retained : 3 ≤ s → ∀ᶠ L : ℝ in atTop, RetainedEstimate Shield.denom L p s (s+1+δ) M κ K b ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → projectedGap P p b ρ →
    ∀ B, isRectangle B →
    |rectangleMass P n B - expansion P A B s n| ≤ C / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  exact corollary_2_6_log_free_of_short_and_retained s p ss hp dp d1 m0 kp Kp bp r0 r1
    (fun hs => Block.short_of_pointwise ss dp d1 m0 (pointwise hs)) retained

end SelfNormalized.Manuscript
open SelfNormalized.Manuscript SelfNormalized.FixedEndpoint
#check corollary_2_6_log_free_two
#check Curve.first_difference
#check Block.adjusted_eval
#check Block.local_integral
#check corollary_2_6_log_free_of_pointwise_and_retained
#print Block.Pointwise
#print Block.Local
#print RetainedEstimate
#print RowsEstimate
#print axioms corollary_2_6_log_free_two
#print axioms Curve.first_difference
#print axioms Shield.relative
#print axioms Block.adjusted_eval
#print axioms Block.short_of_pointwise
#print axioms corollary_2_6_log_free_of_pointwise_and_retained

open Lean in
run_cmd
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (nm, ci) =>
    if (Name.isPrefixOf `SelfNormalized.FixedEndpoint nm) ||
        nm == `SelfNormalized.Manuscript.corollary_2_6 ||
        nm == `SelfNormalized.Manuscript.corollary_2_6_log_free_two ||
        nm == `SelfNormalized.Manuscript.corollary_2_6_log_free_of_short_and_retained ||
        nm == `SelfNormalized.Manuscript.corollary_2_6_log_free_of_pointwise_and_retained ||
        nm == `SelfNormalized.Manuscript.corollary_2_6_fixed_cutoff ||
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
  logInfo m!"Dependency audit passed for {names.length} theorem declarations. Pointwise and RetainedEstimate are explicit premises for orders at least three."
