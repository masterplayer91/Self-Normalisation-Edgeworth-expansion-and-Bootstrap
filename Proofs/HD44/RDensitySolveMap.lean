import HD44.RDensitySolveUnique
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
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

open Matrix
open Uniform.Cubic (On extendI)
open Tilt.Jet (minor_cost minor_pairing)
variable [NeZero p] [NeZero n] {s : Vec p} {Q : Mat p}


/-- The tilt may be selected continuously, even as the spatial point varies
over an unbounded set. We prove linearity using uniqueness on the minor. -/
theorem solve_matrix_map (kp : 0 < κ) (sy : Q.IsHermitian) (el : elliptic Q (κ/2))
    (I : Finset (Fin p)) (hs : ∀ i ∈ I, |s i| = 1) :
    ∃ L : (I → ℝ) →L[ℝ] Vec p, ∀ x : I → ℝ, On (L x) I ∧
      (∀ i ∈ I, (∑ j, (s i * Q i j * s j) * L x j) = extendI I x i) ∧
      ∑ j, (L x j)^2 ≤ (2/κ)^2 * ∑ j : I, x j^2 := by
  choose f hf he hb using solve_matrix kp sy el I hs
  let L : (I → ℝ) →ₗ[ℝ] Vec p :=
    { toFun := f
      map_add' := by
        intro x y
        apply signed_unique kp el hs (hf _)
        · intro i hi
          rw [Pi.add_apply,hf x i hi,hf y i hi,add_zero]
        intro i hi
        simp only [Pi.add_apply,mul_add,sum_add_distrib,he _ i hi,extendI,dif_pos hi]
      map_smul' := by
        intro a x
        apply signed_unique kp el hs (hf _)
        · intro i hi
          simp [hf x i hi]
        intro i hi
        rw [he _ i hi]
        simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
        simp_rw [mul_left_comm _ a,←mul_sum,he _ i hi]
        simp [extendI,hi] }
  exact ⟨L.toContinuousLinearMap,fun x => ⟨hf x,he x,hb x⟩⟩

theorem solve_fit_map (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K β ρ)
    (r : Regime n p M κ) (cl : Mill.closeGram P M 4 Y) (hi : I.card ≤ order n p)
    (hs : ∀ i ∈ I, |s i| = 1) :
    ∃ L : (I → ℝ) →L[ℝ] Vec p, ∀ x : I → ℝ, On (L x) I ∧
      (∀ i ∈ I, (∑ j, (s i * gram Y i j / (n:ℝ) * s j) * L x j) = extendI I x i) ∧
      ∑ j, (L x j)^2 ≤ (2/κ)^2 * ∑ j : I, x j^2 := by
  rcases I.eq_empty_or_nonempty with h|ne
  · subst I
    refine ⟨0,fun x => ⟨fun _ _ => rfl,by simp,?_⟩⟩
    simp only [ContinuousLinearMap.zero_apply,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),
      sum_const_zero]
    positivity
  have ch := scatter_chart mn r cl hi
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have el := block_elliptic kp law.spec ch.sym dp ch.near r.patchable ne
  obtain ⟨L,sol⟩ := solve_matrix_map kp ch.sym el I hs
  refine ⟨L,?_⟩
  intro x
  obtain ⟨ht,e,bd⟩ := sol x
  refine ⟨ht,?_,bd⟩
  intro i he
  refine Eq.trans ?_ (e i he)
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ I
  · simp only [patch,he,hj,and_self,if_true,scatter,mul_div_assoc]
  · simp only [ht j hj,mul_zero]

theorem solve_pop_map (kp : 0 < κ) (law : Laws P M κ K β ρ)
    (I : Finset (Fin p)) (hs : ∀ i ∈ I, |s i| = 1) :
    ∃ L : (I → ℝ) →L[ℝ] Vec p, ∀ x : I → ℝ, On (L x) I ∧
      (∀ i ∈ I, (∑ j, (s i * corrMat P i j * s j) * L x j) = extendI I x i) ∧
      ∑ j, (L x j)^2 ≤ (2/κ)^2 * ∑ j : I, x j^2 := by
  have sy : (corrMat P).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,corrMat]
    exact corr_symm P _ _
  have el : elliptic (corrMat P) (κ/2) := by
    intro x
    exact (mul_le_mul_of_nonneg_right (half_le_self kp.le) (dot_nn x)).trans
      (pop_elliptic law.spec x)
  exact solve_matrix_map kp sy el I hs

end HD44.Six.Counts.SparseRank.Tiles
