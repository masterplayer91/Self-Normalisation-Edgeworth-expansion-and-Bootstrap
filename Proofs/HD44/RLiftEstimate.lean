import HD44.RLiftLinear
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

open Matrix
open Winner (dot)
variable {Q : Mat p} {d : ℝ}

theorem minor_uniform (kp : 0 < κ) (el : elliptic Q (κ/2)) (dp : 0 < d)
    (cov : ∀ i ∈ I, ∀ j ∈ I,Q i j = gram D i j / d)
    (cap : ∀ i ∈ I,0 < columnNorm D i ∧ columnNorm D i ^ 2 ≤ 2*d)
    {A : Matrix I I ℝ} (sol : ∀ i : I, (∑ j : I,Q i j * dualCoords A x j) = x i) :
    let y := minorOperator D d A x
    dot y y ≤ (4/κ) * ∑ j ∈ I, (x j / columnNorm D j)^2 := by
  intro y
  have eq : d * dot y y = ∑ i : I,dualCoords A x i * x i := minor_energy sol cov dp
  have u := minor_cost (half_pos kp) el I _ sol
  rw [←eq] at u
  have v : (∑ i : I, x i ^ 2) ≤ 2*d*(∑ j ∈ I, (x j / columnNorm D j)^2) := by
    rw [←Finset.sum_attach I (fun j => (x j / columnNorm D j)^2),Finset.attach_eq_univ,mul_sum]
    apply sum_le_sum
    intro i _
    obtain ⟨p,h⟩ := cap i i.property
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 p.ne')]
  rw [div_mul_eq_mul_div,le_div_iff₀ kp]
  apply le_of_mul_le_mul_left _ dp
  linarith only [u,v]

/-- Solve on the principal minor only. The map extends by ignoring the
remaining target coordinates. This also applies to a singular full Gram. -/
theorem controlled_minor [NeZero p] (kp : 0 < κ) (sy : Q.IsHermitian)
    (el : elliptic Q (κ/2)) (dp : 0 < d)
    (cov : ∀ i ∈ I, ∀ j ∈ I,Q i j = gram D i j / d)
    (cap : ∀ i ∈ I,0 < columnNorm D i ∧ columnNorm D i ^ 2 ≤ 2*d) :
    Nonempty (Controlled D I (4/κ)) := by
  obtain ⟨U,hu⟩ := (principal (full_pd (half_pos kp) sy el) I).isUnit
  let A := (↑(U⁻¹) : Matrix I I ℝ)
  have sol (x : Vec p) : ∀ i : I,(∑ j : I,Q i j * dualCoords A x j) = x i := by
    have h : (Q.submatrix (fun i : I => i.val) (fun i : I => i.val)).mulVec
        (dualCoords A x) = (fun i : I => x i.val) := by
      unfold dualCoords A
      rw [mulVec_mulVec,← hu, Units.mul_inv,one_mulVec]
    exact fun i => congrFun h i
  exact ⟨⟨LinearMap.toContinuousLinearMap (minorOperator D d A),
     fun x => minor_right (sol x) cov,fun x => minor_uniform kp el dp cov cap (sol x)⟩⟩

end HD44.Six.Counts.SparseRank.Tilt.Jet
