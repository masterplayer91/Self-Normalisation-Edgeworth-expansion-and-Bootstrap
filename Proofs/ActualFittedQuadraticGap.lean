import DistinctSquareFeatures
open MeasureTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Specification Experiments CubeDensityChart EmpiricalFrequency Cramer ShiftedInversion
open PolynomialBandShift (Frame features)

def collectQuad {p k d}(F:Frame p k d)(hd:2≤d)(L:FaceSpace p→L[ℝ]ℝ):V k:=fun m=>
  ∑i,∑j,if squareSlot F hd i j=m then L (matrixUnit i j) else 0

theorem collect_eval {p k d}(F:Frame p k d)(hd:2≤d)(L:FaceSpace p→L[ℝ]ℝ)(x:V p):
    (∑m,collectQuad F hd L m*features F m x)=L ((fun i j=>x i*x j),0,0):=by
  classical
  rw [matrix_coordinates];simp only [collectQuad,Finset.sum_mul]
  rw [Finset.sum_comm];apply sum_congr rfl;intro i _;rw [Finset.sum_comm]
  apply sum_congr rfl;intro j _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true,square_feature] <;> simp

theorem collect_bound {p k d}(F:Frame p k d)(hd:2≤d)(L:FaceSpace p→L[ℝ]ℝ)(m:Fin k):
    |collectQuad F hd L m|≤(p:ℝ)^2*‖L‖:=by
  unfold collectQuad
  apply (abs_sum_le_sum_abs ..).trans
  have val(i j:Fin p):|(if squareSlot F hd i j=m then L (matrixUnit i j) else 0)|≤‖L‖:=by
    split_ifs
    · exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (matrixUnit_norm i j) (norm_nonneg L)).trans_eq (mul_one _))
    · simpa using norm_nonneg L
  apply (sum_le_sum (fun i _=>(abs_sum_le_sum_abs ..).trans (sum_le_sum (fun j _=>val i j)))).trans_eq
  simp;ring

/-- The actual affine fitted rows use a linear numerator and a symmetric
quadratic statistic. Frequency inheritance is from the canonical distinct
monomial lift, in particular the full off-diagonal scatter is allowed. -/
theorem actual_quadratic_row_gap {p k d a:ℕ}{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
    (F:Frame p k d)(hd:2≤d)(X:Ω→V p)(S:Entries p)(ι:Fin a↪Fin p)(ε:V a)
    (L:Fin a→FaceSpace p→L[ℝ]ℝ){b R ρ h H:ℝ}(Hp:0≤H)(bd:∀j,‖L j‖≤H)(sg:∀j,|ε j|=1)
    (small:|h| *(a:ℝ)*((p:ℝ)^2*H)≤1/2)
    (gap:∀t∈PolynomialBandShift.band b R,‖∫x,liftedPhase (fun i z=>features F i (X z)) t x ∂μ‖≤ρ)
    (t:V a)(lo:2*b≤‖t‖)(hi:‖t‖≤R/2):
    ‖phi μ (linLoad (fun x j=>ε j*X x (ι j)-h*L j (squarePart (markRows X S x))) t)‖≤ρ:=by
  let Y:=fun i z=>features F i (X z)
  let u:=ι.trans (linearEmbed F (show 1≤d by omega))
  let D:=fun j=>collectQuad F hd (L j)
  let c:=fun j=> -(h*L j (S,0,0))
  have f:=fitted_vector_gap μ Y u ε h D (0:V k) c (J:=(p:ℝ)^2*H) (by positivity)
    (fun j i=>(collect_bound F hd (L j) i).trans (mul_le_mul_of_nonneg_left (bd j) (sq_nonneg _))) sg small gap t lo hi
  have eq: fittedRows Y u ε h D 0 c=(fun x j=> ε j*X x (ι j)-h*L j (squarePart (markRows X S x))):=by
    funext x j
    have e: squarePart (markRows X S x)=((fun i k=>X x i*X x k),0,0)-(S,0,0):=by
      ext i k <;>simp [squarePart,markRows,unpackMat]
    simp only [fittedRows,Pi.zero_apply,sub_zero,D,Y,c,e,map_sub,Function.Embedding.trans_apply,u,linear_feature,collect_eval];ring
  rw [eq] at f;exact f

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.actual_quadratic_row_gap
