import HD44.CountPrice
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

def corrMat (P : RowLaw p) : Mat p := correl P

theorem factor_matrix (fac : Factor P F) : F * F.transpose = (corrMat P) := by
  ext i j;exact fac i j

theorem positive (sp : spectralBounds P κ K) (kp : 0 < κ) :
    (corrMat P).PosDef := by
  refine ⟨?_,?_⟩
  · ext i j;simp [corrMat,Matrix.conjTranspose_apply,corr_symm P j i]
  intro z nz
  have pos : 0 < ∑ i,z i ^ 2 := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp nz
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero h⟩
  change 0 < dotProduct z ((corrMat P).mulVec z)
  simpa [corrMat,Matrix.mulVec,dotProduct,mul_sum,mul_assoc] using
    (mul_pos kp pos).trans_le (sp z).1

theorem lift (sp : spectralBounds P κ K) (kp : 0 < κ) (fac : Factor P F)
    (y : Vec p) : ∃ h : Vec p,F.mulVec h = y ∧ κ * dot h h ≤ dot y y := by
  obtain ⟨u,hu⟩ := (positive sp kp).isUnit
  let z := (↑(u⁻¹) : Mat p).mulVec y
  have zy : (corrMat P).mulVec z = y := by
    unfold z
    rw [←hu,Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec]
  let h := F.transpose.mulVec z
  have e : F.mulVec h = y := by
    rw [show h = F.transpose.mulVec z from rfl,mulVec_mulVec,factor_matrix fac,zy]
  have eq : dot h h = dot z y := by
    change dotProduct h h = dotProduct z y
    conv_rhs => rw [←e,Matrix.dotProduct_mulVec]
    have v : h = Matrix.vecMul z F := by
      ext i; simp [h,Matrix.vecMul,Matrix.mulVec,dotProduct,mul_comm]
    rw [v]
  have b : κ * dot z z ≤ dot z y := by
    change κ * (∑ i, z i * z i) ≤ dotProduct z y
    conv_rhs => rw [←zy]
    simpa [corrMat,pow_two,Matrix.mulVec,dotProduct,mul_sum,mul_assoc] using (sp z).1
  have a : 0 ≤ ∑ i,(κ*z i-y i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,mul_pow,sum_add_distrib,sum_sub_distrib,mul_assoc,←mul_sum] at a
  refine ⟨h,e,?_⟩
  rw [eq]
  unfold dot at *
  simp only [sq] at a
  linarith only [a,mul_le_mul_of_nonneg_left b kp.le]

theorem unit_lift (sp : spectralBounds P κ K) (kp : 0 < κ) (fac : Factor P F)
    (j : Fin p) : ∃ h : Vec p, (∀ i, F.mulVec h i = if i=j then 1 else 0) ∧ dot h h ≤ 1/κ := by
  obtain ⟨h,e,c⟩ := lift sp kp fac (fun i => if i=j then 1 else 0)
  refine ⟨h,congrFun e,?_⟩
  rw [le_div_iff₀ kp,mul_comm]
  simpa [corrMat,dot,ite_mul] using c

end Counts
end HD44.Six
