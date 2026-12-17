import HD44.RLiftBlock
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

def dualCoords (A : Matrix I I ℝ) (x : Vec p) := A.mulVec (fun i => x i.val)

def minorOperator (D : Rows m p) (d : ℝ) (A : Matrix I I ℝ) : Vec p →ₗ[ℝ] Vec m where
  toFun x r := ∑ i : I, D r i * dualCoords A x i / d
  map_add' x y := by
    funext r
    simp only [dualCoords,mulVec,dotProduct,Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' c x := by
    funext r
    simp only [dualCoords,mulVec,dotProduct,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [←mul_div_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring

theorem minor_right {A : Matrix I I ℝ}
    (sol : ∀ i : I, (∑ j : I,Q i j * dualCoords A x j) = x i)
    (cov : ∀ i ∈ I, ∀ j ∈ I,Q i j = gram D i j / d)
    (j : Fin p) (hj : j ∈ I) :
    col D j (minorOperator D d A x) = x j := by
  refine Eq.trans ?_ (sol ⟨j,hj⟩)
  change (∑ r, (∑ i : I, D r i * dualCoords A x i / d) * D r j) =
    ∑ i : I, Q j i * dualCoords A x i
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [cov j hj i i.property,gram,sum_div,sum_mul]
  apply sum_congr rfl
  intro r _
  ring

theorem minor_energy {A : Matrix I I ℝ}
    (sol : ∀ i : I, (∑ j : I,Q i j * dualCoords A x j) = x i)
    (cov : ∀ i ∈ I, ∀ j ∈ I,Q i j = gram D i j / d) (dp : 0 < d) :
    let y := minorOperator D d A x
    d * dot y y = ∑ i : I, dualCoords A x i * x i := by
  intro y
  have h : d * dot y y = ∑ i : I, dualCoords A x i * col D i y := by
    change d * (∑ r, (∑ i : I, D r i * dualCoords A x i / d) * y r) =
      ∑ i : I, dualCoords A x i * (∑ r, y r * D r i)
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro r _
    field_simp; ring
  exact h.trans (sum_congr rfl fun i _ => congrArg (dualCoords A x i * ·)
    (minor_right sol cov i i.property))

end HD44.Six.Counts.SparseRank.Tilt.Jet
