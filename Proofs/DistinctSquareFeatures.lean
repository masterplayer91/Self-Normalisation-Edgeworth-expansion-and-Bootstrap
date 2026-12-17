import PhysicalCubeCrossing
import AffineLiftBand
import EmpiricalProjectedBand
open MeasureTheory ProbabilityTheory Real Finset Set MvPolynomial
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Specification Experiments CubeDensityChart
open PolynomialBandShift (Frame)
open PolynomialBandShift (features)

private theorem sdegree {p}(e:PolynomialBandShift.E p):PolynomialBandShift.deg e=∑i,e i:=Finsupp.sum_fintype _ _ (fun _=>rfl)

def linearSlot {p k d}(F:Frame p k d)(hd:1≤d)(j:Fin p):Fin k:=
    (F.complete (Finsupp.single j 1) (by simp) (by simpa [PolynomialBandShift.deg] using hd)).choose

private theorem linear_spec {p k d}(F:Frame p k d)(hd:1≤d)(j:Fin p):F.ex (linearSlot F hd j)=Finsupp.single j 1:=
    (F.complete (Finsupp.single j 1) (by simp) (by simpa [PolynomialBandShift.deg] using hd)).choose_spec

def linearEmbed {p k d}(F:Frame p k d)(hd:1≤d):Fin p↪Fin k:=⟨linearSlot F hd,by
  intro i j e;have z:=congrArg F.ex e;simp only [linear_spec] at z;by_contra h
  have zz:=congrFun (congrArg DFunLike.coe z) i;simp [Finsupp.single_apply,h,Ne.symm h] at zz⟩

private theorem quad_known {p k d}(F:Frame p k d)(hd:2≤d)(i j:Fin p):
    ∃l,F.ex l=Finsupp.single i (1:ℕ)+Finsupp.single j 1:=by
  apply F.complete
  · intro z
    have w:=congrFun (congrArg DFunLike.coe z) i
    by_cases hi:j=i <;>simp [Finsupp.single_apply,hi] at w
  · rw [sdegree];simp only [Finsupp.add_apply,Finset.sum_add_distrib]
    simpa [Finsupp.single_apply] using hd

def squareSlot {p k d}(F:Frame p k d)(hd:2≤d)(i j:Fin p):Fin k:=(quad_known F hd i j).choose

theorem linear_feature {p k d}(F:Frame p k d)(hd:1≤d)(j:Fin p)(x:PolynomialBandShift.V p):
    features F (linearEmbed F hd j) x=x j:=by simp [linearEmbed,features,linear_spec,eval_monomial,Finsupp.prod_single_index]

theorem square_feature {p k d}(F:Frame p k d)(hd:2≤d)(i j:Fin p)(x:PolynomialBandShift.V p):
    features F (squareSlot F hd i j) x=x i*x j:=by
  have eq:(monomial (Finsupp.single i (1:ℕ)) (1:ℝ):PolynomialBandShift.Poly p)*monomial (Finsupp.single j 1) 1=
      monomial (Finsupp.single i 1+Finsupp.single j 1) 1:=by rw [monomial_mul,one_mul]
  rw [features,show F.ex (squareSlot F hd i j)=_ from (quad_known F hd i j).choose_spec,←eq,map_mul]
  simp [eval_monomial,Finsupp.prod_single_index]

def matrixUnit {p}(i j:Fin p):FaceSpace p:=((fun k l=>if i=k then (if j=l then 1 else 0) else 0),0,0)

theorem matrixUnit_norm {p}(i j:Fin p):‖matrixUnit i j‖≤1:=by
  let A:Entries p:=fun k l=>if i=k then (if j=l then 1 else 0) else 0
  have b(k l:Fin p):‖A k l‖≤1:=by
    dsimp [A];split_ifs <;>norm_num
  have m:‖A‖≤1:=(pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    (fun k=>(pi_norm_le_iff_of_nonneg (by norm_num)).mpr (b k))
  simpa [matrixUnit,A,Prod.norm_def] using m

theorem matrix_coordinates {p}(L:FaceSpace p→L[ℝ]ℝ)(S:Entries p):
    L (S,0,0)=∑i,∑j,L (matrixUnit i j)*S i j:=by
  classical
  have id: ((S,0,0):FaceSpace p)=∑i,∑j,(S i j) • matrixUnit i j:=by
    ext i j <;>simp [matrixUnit,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,eq_comm]
  rw [id,map_sum];apply sum_congr rfl;intro i _;rw [map_sum];apply sum_congr rfl;intro j _
  rw [map_smul,smul_eq_mul,mul_comm]

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.matrix_coordinates
#print axioms SelfNormalized.EmpiricalCube.square_feature
