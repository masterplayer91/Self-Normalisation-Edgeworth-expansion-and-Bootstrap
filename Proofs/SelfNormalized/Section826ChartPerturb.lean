import FittedCritical
import ScatterGapAlgebra
import SelfNormalized.Section826GramJets
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.CubeDensityChart
open SelfNormalized.EmpiricalGaussian (spectrum normalize_matrix standardized)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
open scoped Topology ContDiff
variable {R S:Entries p} {κ U η D b ε:ℝ}

structure Correlation (R:Entries p) (κ U:ℝ):Prop where
  symm:∀i j,R i j=R j i
  diag:∀i,R i i=1
  bd:∀i j, |R i j|≤1
  spec:spectrum (Matrix.of R) κ U

theorem Correlation.perturb (cor:Correlation R κ U) (en:0≤ε) (es:ε≤1/2)
    (small:36*(p:ℝ)*ε≤κ/2) (near:‖S-R‖≤ε):
    (∀i,1/2≤S i i) ∧ spectrum (scaleScatter (Matrix.of S)) (κ/2) (U+κ/2):=by
  have close:∀i j,|S i j-R i j|≤ε:=by
    intro i j
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (norm_le_pi_norm ((S-R) i) j).trans ((norm_le_pi_norm (S-R) i).trans near)
  have floor:∀i,1/2≤S i i:=by
    intro i
    have l:=(abs_le.mp (close i i)).1
    rw [cor.diag] at l
    linarith
  refine ⟨floor,?_⟩
  let B:=scaleScatter (Matrix.of S)
  have entry(i j):|B i j-R i j|≤36*ε:=by
    have bd:=normalize_matrix (Matrix.of R) (Matrix.of S) (by norm_num:0<(1/4:ℝ))
      zero_le_one en (fun i=>by simp [cor.diag];norm_num)
      (fun i=>by rw [Matrix.of_apply];linarith [floor i]) cor.bd close i j
    have orig:standardized (Matrix.of R) i j=R i j:=by simp [standardized,cor.diag]
    rw [orig] at bd
    norm_num at bd
    exact bd
  intro v
  have h:=SelfNormalized.EmpiricalReservoir.form_dev B R v (e:=36*ε) (by positivity) entry
  let u:=SelfNormalized.EmpiricalReservoir.energy v
  have up:0≤u:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have z:=cor.spec v
  simp only [SelfNormalized.GaussianOrthant.bil,←mul_assoc,Matrix.of_apply] at z ⊢
  change κ*u≤SelfNormalized.EmpiricalReservoir.form R v ∧
    SelfNormalized.EmpiricalReservoir.form R v≤U*u at z
  change (κ/2)*u≤SelfNormalized.EmpiricalReservoir.form B v ∧
    SelfNormalized.EmpiricalReservoir.form B v≤(U+κ/2)*u
  constructor <;> nlinarith only [z.1,z.2,(abs_le.mp h).1,(abs_le.mp h).2,
    mul_le_mul_of_nonneg_right small up]

#print axioms Correlation.perturb

end SelfNormalized.TwoRunBounds
end
