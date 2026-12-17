import HD44.SymmetricMean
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
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

theorem gram_row (G : Mat p) (i : Fin p) : (G*G.transpose) i = G.mulVec (G i) := by
  ext j;simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm]

theorem trans_row (F W : Mat p) (i : Fin p) : (F*W) i = W.transpose.mulVec (F i) := by
  ext j;simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm]

theorem right_inv (sp : spectralBounds P κ K) (kp : 0 < κ) (fac : Factor P F) :
    ∃ H : Mat p,F * H = 1 := by
  obtain ⟨u,hu⟩ := (positive sp kp).isUnit
  refine ⟨F.transpose * (↑(u⁻¹) : Mat p),?_⟩
  rw [←Matrix.mul_assoc,factor_matrix fac,←hu,Units.mul_inv]

theorem lower_factor (sp : spectralBounds P κ K) (kp : 0 < κ) (fac : Factor P F)
    (x : Vec p) : κ * dot x x ≤ dot (F.mulVec x) (F.mulVec x) := by
  obtain ⟨H,he⟩ := right_inv sp kp fac
  obtain ⟨y,ye,yu⟩ := lift sp kp fac (F.mulVec x)
  have r := congrArg (fun z => H.mulVec z) ye
  simp only [mulVec_mulVec,Matrix.mul_eq_one_comm.mp he,Matrix.one_mulVec] at r
  rwa [r] at yu

theorem aligned (sp : spectralBounds P κ K) (kp : 0 < κ) (fac : Factor P F) (ps : Q.PosSemidef) :
    ∃ W : Mat p,W.PosSemidef ∧ (F*W)*(F*W).transpose=Q := by
  obtain ⟨H,he⟩ := right_inv sp kp fac
  have ps' : (H * Q * H.transpose).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using ps.mul_mul_conjTranspose_same H
  refine ⟨ps'.sqrt,ps'.posSemidef_sqrt,?_⟩
  have sy : ps'.sqrt.transpose=ps'.sqrt := ps'.posSemidef_sqrt.1
  rw [transpose_mul,sy,←Matrix.mul_assoc,Matrix.mul_assoc F,ps'.sqrt_mul_self,
    ←Matrix.mul_assoc F,←Matrix.mul_assoc F,he,Matrix.one_mul,Matrix.mul_assoc,
    ←transpose_mul,he,transpose_one,Matrix.mul_one]

theorem positive_move (ps : W.PosSemidef) (d : Vec p) :
    dot d d ≤ dot (W.mulVec d+d) (W.mulVec d+d) := by
  have nn : 0 ≤ dot d (W.mulVec d) := ps.2 d
  rw [dot_add,dot_sym (W.mulVec d) (_+_),dot_add,dot_sym d (_+_),dot_add,
    dot_sym (W.mulVec d) d]
  linarith only [nn,dot_nn (W.mulVec d)]

/-- Couple two Gaussian laws by using the same standard normal vector.
Each row error depends only on the corresponding covariance row. -/
theorem coupled (sp : spectralBounds P κ K) (kp : 0 < κ) (fac : Factor P F)
    (ps : Q.PosSemidef) :
    ∃ G : Mat p,G * G.transpose = Q ∧ ∀ j,
      κ * dot (G j - F j) (G j - F j) ≤ dot ((Q-corrMat P) j) ((Q-corrMat P) j) := by
  obtain ⟨W,pw,eq⟩ := aligned sp kp fac ps
  refine ⟨F*W,eq,?_⟩
  intro j
  let d := (F*W) j - F j
  have sy : W.transpose=W := pw.1
  have id : (Q-corrMat P) j = F.mulVec (W.mulVec d+d) := by
    change Q j - corrMat P j = _
    rw [←eq,←factor_matrix fac,gram_row,gram_row,←mulVec_mulVec]
    unfold d
    rw [mulVec_add,mulVec_sub W,mulVec_sub F,trans_row F W,sy]
    simp only [mulVec_sub];abel
  rw [id]
  exact (mul_le_mul_of_nonneg_left (positive_move pw d) kp.le).trans
    (lower_factor sp kp fac _)

end Counts
end HD44.Six
