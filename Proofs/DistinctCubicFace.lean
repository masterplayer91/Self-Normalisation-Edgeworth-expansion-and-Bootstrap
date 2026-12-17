import CorrectedFaceMarks
import DistinctSquareFeatures
open MeasureTheory Real Finset Set MvPolynomial
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification Experiments EmpiricalCube EmpiricalFrequency ShiftedInversion
open PolynomialBandShift (Frame features)

private theorem cube_known {p k d}(F:Frame p k d)(hd:3≤d)(i j l:Fin p):
    ∃r,F.ex r=Finsupp.single i (1:ℕ)+Finsupp.single j 1+Finsupp.single l 1:=by
  apply F.complete
  · intro e
    have w:=congrFun (congrArg DFunLike.coe e) i
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.coe_zero,Pi.zero_apply] at w
    omega
  · rw [show ∀a:PolynomialBandShift.E p,PolynomialBandShift.deg a=∑i,a i from fun a=>Finsupp.sum_fintype _ _ (fun _=>rfl)]
    simp only [Finsupp.add_apply,Finset.sum_add_distrib]
    simpa [Finsupp.single_apply] using hd

def cubeSlot {p k d}(F:Frame p k d)(hd:3≤d)(i j l:Fin p):Fin k:=(cube_known F hd i j l).choose

theorem cube_feature {p k d}(F:Frame p k d)(hd:3≤d)(i j l:Fin p)(x:V p):
    features F (cubeSlot F hd i j l) x=x i*x j*x l:=by
  let un:Fin p→PolynomialBandShift.Poly p:=fun j=>monomial (Finsupp.single j (1:ℕ)) (1:ℝ)
  have eq:un i*un j*un l=monomial (Finsupp.single i 1+Finsupp.single j 1+Finsupp.single l 1) 1:=by simp [un,monomial_mul]
  rw [features,show F.ex (cubeSlot F hd i j l)=_ from (cube_known F hd i j l).choose_spec,←eq,map_mul,map_mul]
  simp [un,eval_monomial,Finsupp.prod_single_index]

def fitSlot {p k d}(F:Frame p k d)(hd:3≤d)(i:Fin (faceCount p)):Fin k:=
  match (faceSlot p).symm i with
  | .inl (j,l)=>squareSlot F (by omega) j l
  | .inr (.inl (a,b,c))=>cubeSlot F hd a b c
  | .inr (.inr j)=>linearEmbed F (by omega) j

def fitScale {p:ℕ}(h:ℝ)(i:Fin (faceCount p)):ℝ:=
  match (faceSlot p).symm i with
  | .inr (.inl _)=>h
  | _=>1

theorem raw_fit_coordinate {p k d}(F:Frame p k d)(hd:3≤d)(h:ℝ)(x:V p)(i):
  faceCell false h x i=fitScale h i*features F (fitSlot F hd i) x:=by
  unfold faceCell fitScale fitSlot
  rcases (faceSlot p).symm i with ⟨j,l⟩|⟨a,b,c⟩|j
  · simp [square_feature]
  · simp [cube_feature];ring
  · simp [linear_feature]

def cubeCoeffs {p k d}(F:Frame p k d)(hd:3≤d)(h:ℝ)(L:V (faceCount p)→L[ℝ]ℝ)(u:Fin k):ℝ:=
  ∑i,if fitSlot F hd i=u then L (Pi.single i 1)*fitScale h i else 0

theorem cube_coefficient_bound {p k d}(F:Frame p k d)(hd:3≤d){h:ℝ}(h1:|h|≤1)
    (L:V (faceCount p)→L[ℝ]ℝ)(u:Fin k):|cubeCoeffs F hd h L u|≤(faceCount p:ℝ)*‖L‖:=by
  have B(i:Fin (faceCount p)):|fitScale h i|≤1:=by
    unfold fitScale;rcases (faceSlot p).symm i with _|_|_;all_goals first | exact h1 | norm_num
  have unit(i:Fin (faceCount p)):‖(Pi.single i 1:V (faceCount p))‖≤1:=by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2;intro j;by_cases e:j=i <;>simp [Pi.single_apply,e]
  unfold cubeCoeffs
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (s:=Finset.univ) (fun i _=>show |(if fitSlot F hd i=u then L (Pi.single i 1)*fitScale h i else 0)|≤‖L‖ by
    split_ifs
    · rw [abs_mul];exact (mul_le_mul (((L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (unit i) (norm_nonneg _)).trans_eq (mul_one _)))) (B i) (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    · simpa using norm_nonneg L)).trans_eq
  simp

theorem cube_coefficients_identify {p k d}(F:Frame p k d)(hd:3≤d)(h:ℝ)
    (L:V (faceCount p)→L[ℝ]ℝ)(x:V p):
    ∑u,cubeCoeffs F hd h L u*features F u x=L (faceCell false h x):=by
  have decomp:faceCell false h x=∑i,(faceCell false h x i) • (Pi.single i 1:V (faceCount p)):=by
    funext i;simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  unfold cubeCoeffs;simp only [Finset.sum_mul]
  rw [Finset.sum_comm,decomp,map_sum];apply sum_congr rfl;intro i _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true,map_smul,smul_eq_mul,raw_fit_coordinate F hd]
  simp;ring
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.cube_coefficients_identify
