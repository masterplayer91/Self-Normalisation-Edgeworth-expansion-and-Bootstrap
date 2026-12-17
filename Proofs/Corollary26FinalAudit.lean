import Corollary26Endpoint

/-! Final audit for the log-free fixed-dimensional result. -/
open SelfNormalized.Manuscript SelfNormalized.FixedEndpoint
#check Short.pointwise
#check Mixed.retained_endpoint
#check corollary_2_6_log_free
#check corollary_2_6_log_free_sup
#check corollary_2_6_log_free_integer

#print axioms Short.pointwise
#print axioms Mixed.conditional_density_reg
#print axioms Mixed.remove_noise
#print axioms Mixed.retained_endpoint
#print axioms corollary_2_6_log_free
#print axioms corollary_2_6_log_free_sup
#print axioms corollary_2_6_log_free_integer

open Lean in
run_cmd
  let env ← getEnv
  let targets := [``corollary_2_6_log_free, ``corollary_2_6_log_free_sup, ``corollary_2_6_log_free_integer]
  let names := env.constants.toList.filterMap fun (nm, ci) =>
    if (Name.isPrefixOf `SelfNormalized.FixedEndpoint nm) || targets.contains nm ||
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
  for nm in targets do
    unless names.contains nm do
      throwError "missing theorem {nm}"
  let (_, report) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in report.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom dependency {ax}"
  logInfo m!"Dependency audit passed for {names.length} theorem declarations. All three final corollaries included."
