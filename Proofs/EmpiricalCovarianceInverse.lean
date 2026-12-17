import EmpiricalGaussianInverse
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalGaussian
open Experiments Specification OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil)
private theorem bil_dot {p:ℕ}(M:Matrix (Fin p) (Fin p) ℝ)(x y:Vec p):
    bil M x y=dotProduct x (M.mulVec y):=by simp [bil,Matrix.mulVec,dotProduct,Finset.mul_sum]
private theorem bil_sym {p:ℕ}(M:Matrix (Fin p) (Fin p) ℝ)(sym:∀i j,M i j=M j i)(x y:Vec p):
    bil M x y=bil M y x:=by
  unfold bil;rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  rw [sym j i];ring

theorem inverse_energy {p:ℕ}(R H:Matrix (Fin p) (Fin p) ℝ)(iv:H*R=1)
   {κ:ℝ}(kp:0<κ)(lo:∀x,κ*qsize x≤bil R x x)(x:Vec p):
   qsize (H.mulVec x)≤κ⁻¹^2*qsize x:=by
  let y:=H.mulVec x
  have inv:R.mulVec y=x:=by dsimp only [y];rw [Matrix.mulVec_mulVec,Matrix.mul_eq_one_comm.mp iv,Matrix.one_mulVec]
  have dot:κ*qsize y≤dotProduct y x:=by simpa only [bil_dot,inv] using lo y
  have yn:0≤qsize y:=Finset.sum_nonneg fun i _=>sq_nonneg _
  have yn':0≤κ*qsize y:=mul_nonneg kp.le yn
  have sq: (dotProduct y x)^2≤qsize y*qsize x:=Finset.sum_mul_sq_le_sq_mul_sq _ y x
  by_cases yz:qsize y=0
  · change qsize y≤_;rw [yz];exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have yp:=lt_of_le_of_ne yn (Ne.symm yz)
  have upper:= (pow_le_pow_left₀ yn' dot 2).trans sq
  have mul: (κ^2*qsize y)*qsize y≤qsize x*qsize y:=by nlinarith only [upper]
  have bound: κ^2*qsize y≤qsize x:=(mul_le_mul_iff_of_pos_right yp).mp mul
  change qsize y≤_
  calc qsize y=κ⁻¹^2*(κ^2*qsize y):=by field_simp
       _≤_:=mul_le_mul_of_nonneg_left bound (sq_nonneg _)

theorem inverse_perturb {p:ℕ}(R S H J:Matrix (Fin p) (Fin p) ℝ)(rs:∀i j,R i j=R j i)
    (iv:H*R=1)(jv:J*S=1) {κ ε:ℝ}(kp:0<κ)(ep:0≤ε)
    (lr:∀x,κ*qsize x≤bil R x x)(ls:∀x,κ*qsize x≤bil S x x)
    (diff:∀i j,|S i j-R i j|≤ε)(x:Vec p):
    |bil H x x-bil J x x|≤((p:ℝ)^2*κ⁻¹^2*ε)*qsize x:=by
  let y:=H.mulVec x;let z:=J.mulVec x
  have ry:R.mulVec y=x:=by dsimp only [y];rw [Matrix.mulVec_mulVec,Matrix.mul_eq_one_comm.mp iv,Matrix.one_mulVec]
  have sz:S.mulVec z=x:=by dsimp only [z];rw [Matrix.mulVec_mulVec,Matrix.mul_eq_one_comm.mp jv,Matrix.one_mulVec]
  have idH:bil H x x=bil S y z:=by rw [bil_dot,bil_dot,sz];exact dotProduct_comm ..
  have idJ:bil J x x=bil R y z:=by rw [bil_sym R rs y z,bil_dot,bil_dot,ry];exact dotProduct_comm ..
  have E: bil S y z-bil R y z=∑i,∑j,y i*((S i j-R i j)*z j):=by
    simp only [bil,←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  rw [idH,idJ,E]
  have byy:=inverse_energy R H iv kp lr x
  have bzz:=inverse_energy S J jv kp ls x
  have bnd(i j:Fin p): |y i| *|z j|≤κ⁻¹^2*qsize x:=by
    have yi:(y i)^2≤qsize y:=Finset.single_le_sum (fun k (_:k∈Finset.univ)=>sq_nonneg (y k)) (Finset.mem_univ i)
    have zj:(z j)^2≤qsize z:=Finset.single_le_sum (fun k (_:k∈Finset.univ)=>sq_nonneg (z k)) (Finset.mem_univ j)
    have aa:=sq_nonneg (|y i|-|z j|)
    nlinarith only [yi.trans byy,zj.trans bzz,aa,sq_abs (y i),sq_abs (z j)]
  let B:=κ⁻¹^2*qsize x
  calc |∑i,∑j,y i*((S i j-R i j)*z j)|≤∑i,|∑j,y i*((S i j-R i j)*z j)|:=Finset.abs_sum_le_sum_abs ..
       _≤∑i:Fin p,∑j:Fin p,B*ε:=by
         apply Finset.sum_le_sum;intro i _
         apply (Finset.abs_sum_le_sum_abs ..).trans
         apply Finset.sum_le_sum;intro j _
         rw [abs_mul,abs_mul]
         calc _= (|y i| *|z j|)*|S i j-R i j|:=by ring
              _≤_:=mul_le_mul (bnd i j) (diff i j) (abs_nonneg _) ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans (bnd i j))
       _=_:=by simp [B];ring

end SelfNormalized.EmpiricalGaussian
