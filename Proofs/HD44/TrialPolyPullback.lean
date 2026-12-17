import HD44.TrialPolyTransfer
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

open scoped ContDiff Matrix
open Winner (dot freq V spatial)

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

variable {x₀ : Arr p} {r : ℝ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

variable {H : Square p} {R : Square n} {a : Vec p}

def pullback (D : Rows n p) (R : Square n) (a : Vec p) : Rows n p :=
  fun i j => (Rᵀ * data D) i j / a j

theorem pullback_cov (L : Tilt.Lift D I) (e : R * Rᵀ = 1 + extend L H) {i j : Fin p}
    (hi : i ∈ I) (hj : j ∈ I) :
    gram (pullback D R a) i j = (gram D i j + H i j)/(a i * a j) := by
  let V := Rᵀ * data D
  have eq : Vᵀ * V = (data D)ᵀ * data D + (data D)ᵀ * extend L H * data D := by
    unfold V
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,← Matrix.mul_assoc, Matrix.mul_assoc
      _ R Rᵀ,e,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul]
  have h := congrArg (fun X : Square p => X i j) eq
  simp only [Matrix.add_apply,selected L H hi hj] at h
  simp only [gram,pullback,div_mul_div_comm,← sum_div]
  exact congrArg (fun t => t / (a i * a j)) h

theorem pullback_col (D : Rows n p) (R : Square n) (a : Vec p) (z : Vec n) (j : Fin p) :
    Tilt.col (pullback D R a) j z = Tilt.col D j (R *ᵥ z) / a j := by
  simp only [Tilt.col,pullback,mul_div_assoc',←sum_div,Matrix.mul_apply,data,Matrix.of_apply,
    Matrix.transpose_apply,Matrix.mulVec,dotProduct,mul_sum,sum_mul]
  rw [sum_comm]
  refine congrArg (· / a j) ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

def fixed (D : Rows n p) (I : Finset (Fin p)) (r : ℝ) : Set (Vec n) :=
  {z | ∀ j ∈ I,r * columnNorm D j < |Tilt.col D j z|}

theorem fixed_meas (D : Rows n p) (I : Finset (Fin p)) (r : ℝ) :
    MeasurableSet (fixed D I r) := by
  unfold fixed
  simp_rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (by unfold Tilt.col; fun_prop)

theorem pullback_hits (h : ∀ j ∈ I,
    0 < columnNorm (pullback D R a) j ∧ 0 < a j ∧
    s * columnNorm (pullback D R a) j * a j = r * columnNorm D j) :
    hits (pullback D R a) s I = transformed (fixed D I r) R := by
  unfold hits transformed fixed
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  obtain ⟨cp,ap,eq⟩ := h j hj
  change s < |Tilt.col _ j z / columnNorm _ j| ↔ _
  rw [pullback_col,abs_div,abs_of_pos cp,lt_div_iff₀ cp,abs_div,abs_of_pos ap,
    lt_div_iff₀ ap,eq]

end HD44.Six.Counts.SparseRank.TrialPoly
