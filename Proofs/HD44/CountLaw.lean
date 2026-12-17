import HD44.EmpiricalJets
import HD44.Heat
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair
open scoped Classical
abbrev Mat (p : ℕ) := Matrix (Fin p) (Fin p) ℝ
variable {q : ℝ} {F : Mat p}

def Factor (P : RowLaw p) (F : Mat p) :=
  ∀ i j, (∑ l,F i l*F j l)=correl P i j

theorem factor_exists (kn : 0 ≤ κ) (sp : spectralBounds P κ K) : ∃ F, Factor P F := by
  let R : Mat p := correl P
  have ps : R.PosSemidef := by
    refine ⟨?_,?_⟩
    · ext i j; simp [R,Matrix.conjTranspose_apply,corr_symm P j i]
    · intro z; change 0 ≤ dotProduct z (R.mulVec z)
      apply (mul_nonneg kn (sum_nonneg fun i _ => sq_nonneg (z i))).trans
      simpa [R,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc] using (sp z).1
  have sy : ps.sqrt.transpose=ps.sqrt := ps.posSemidef_sqrt.1
  have sq : ps.sqrt * ps.sqrt.transpose=R := by rw [sy,ps.sqrt_mul_self]
  exact ⟨ps.sqrt,fun i j => congrFun (congrFun sq i) j⟩

def table (F : Mat p) (q : ℝ) := gaussianWeight F (fun _ => Set.Icc (-q) q)
theorem table_nn (F : Mat p) (q : ℝ) (J : Finset (Fin p)) :
    0 ≤ table F q J := measureReal_nonneg

theorem joint_eq (F : Mat p) (q : ℝ) (J : Finset (Fin p)) :
    joint (table F q) J = (standardArray p).real
      {x | ∀ j ∈ J,q < |correlatedObservation F x j|} := by
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have f : Measurable (correlatedObservation F) := by unfold correlatedObservation;fun_prop
  change RectangleSieve.intersection _ J = _
  unfold table gaussianWeight
  rw [RectangleSieve.atoms_intersection _ _ (fun T =>
    (measurable_pattern (fun _ => Set.Icc (-q) q) (fun _ => measurableSet_Icc) T).preimage f)]
  congr 1
  ext x
  simp [Finset.subset_iff,violations,exitPattern,←abs_le,not_le]

theorem singleton (std : standardRows P) (fac : Factor P F) (j : Fin p) (q : ℝ) :
    joint (table F q) {j} = gaussTail q := by
  have diag (i) : (F*F.transpose) i i=1 := by
    simpa [Matrix.mul_apply] using (fac i i).trans (std i).2
  have c := ProjectedSandwich.factorLaw_marginal F diag j
  have hf : Measurable F.mulVec := by unfold Matrix.mulVec dotProduct;fun_prop
  rw [ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply j) hf] at c
  rw [joint_eq]
  simp only [Finset.mem_singleton,forall_eq]
  unfold gaussTail
  have hs : MeasurableSet {x : ℝ | q < |x|} := measurableSet_lt measurable_const measurable_id.abs
  rw [←c,map_measureReal_apply ((measurable_pi_apply j).comp hf) hs]
  rfl

theorem holder [NeZero p] (kp : 0 < K) (law : Laws P M κ K b ρ) (fac : Factor P F) (q : ℝ) :
    CountHolder (table F q) (fun j => joint (table F q) {j}) K := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p =>
    exact GaussianCountClosure.countHolder_bounded_intervals P F kp law.std law.spec fac
      (fun _ => Set.Icc (-q) q) (fun _ => inferInstance)
      (fun _ => bddBelow_Icc) (fun _ => bddAbove_Icc)
end Counts
end HD44.Six
