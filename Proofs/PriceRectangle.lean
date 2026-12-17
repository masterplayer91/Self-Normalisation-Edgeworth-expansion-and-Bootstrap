import PriceIdentity
import EmpiricalGaussianCritical
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification

def Fbox {p:ℕ}(I:Fin p→Set ℝ)(A:M p)(u:Vec p):ℝ:=markAvg I 0 A u

theorem markAvg_mixture {p:ℕ}(I:Fin p→Set ℝ)(a:Fin p→ℕ)(A:M p)(u:Vec p):
    markAvg I a A u=markedMixture (gamma p) I (fun i x=>A.mulVec x i) a u:=by
  unfold markAvg markedMixture mk;simp only [Pi.add_apply,add_comm]
  rfl

theorem bump_apply {p:ℕ}(a:Fin p→ℕ)(i k:Fin p):bump a i k=a k+if i=k then 1 else 0:=by
  by_cases h:i=k
  · subst k;simp [bump]
  · simp [bump,h,Ne.symm h]

theorem hessian_actual {p:ℕ}(I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(A:M p)(i j:Fin p)(u:Vec p):
    ddWord (Fbox I A) [i,j] u=markAvg I (bump (bump 0 i) j) A u:=by
  have e:Fbox I A=markedMixture (gamma p) I (fun i x=>A.mulVec x i) (fun _=>0):=funext (markAvg_mixture I 0 A)
  have sm(k):Measurable (fun x=>A.mulVec x k):=by unfold Matrix.mulVec dotProduct;fun_prop
  rw [e,mixture_word_derivative (gamma p) I hi _ sm,markAvg_mixture]
  congr 2;funext k;simp only [bump_apply,List.count_cons,List.count_nil,Pi.zero_apply,beq_iff_eq]; by_cases ik:i=k <;> by_cases jk:j=k <;>simp_all

theorem sym_hessian {p:ℕ}(I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(A:M p)(i j:Fin p)(u:Vec p):
    ddWord (Fbox I A) [i,j] u=ddWord (Fbox I A) [j,i] u:=by
  rw [hessian_actual I hi,hessian_actual I hi]
  congr 2;funext k;simp [bump_apply,add_comm]

theorem gram_contraction {p:ℕ}(A B H:M p)(sym:∀i j,H i j=H j i):
   (∑i,∑j,∑l,B i j*A l j*H i l)=(∑i,∑l,(B*A.transpose+A*B.transpose) i l*H i l)/2:=by
  let w:=∑i,∑l,∑j,B i j*A l j*H i l
  have direct: (∑i,∑j,∑l,B i j*A l j*H i l)=w:=by
    apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
  have other:(∑i,∑l,∑j,A i j*B l j*H i l)=w:=by
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro l _;apply Finset.sum_congr rfl;intro j _
    rw [sym l i];ring
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,add_mul,Finset.sum_add_distrib,Finset.sum_mul,direct,other]
  change w=(w+w)/2;ring

/-- Gaussian Price identity for every Borel hyper-rectangle with a nonzero
independent standard Gaussian component, including open and unbounded faces.
H is the actual spatial Hessian of the same rectangle probability. -/
theorem box_price {p:ℕ}(I:Fin (p+1)→Set ℝ)(hi:∀i,MeasurableSet (I i))(A B:M (p+1))(u:Vec (p+1)):
    HasDerivAt (fun t:ℝ=>Fbox I (A+t • B) u)
      ((∑i,∑j,(B*A.transpose+A*B.transpose) i j*ddWord (Fbox I A) [i,j] u)/2) 0:=by
  let H:M (p+1):=fun i j=>ddWord (Fbox I A) [i,j] u
  rw [←gram_contraction A B H (fun i j=>sym_hessian I hi A _ _ u)]
  simpa only [H,hessian_actual I hi] using price_mark I hi 0 A B u

/-- Exact agreement with the original Gaussian Gram-factor rectangle law. -/
theorem factor_Fbox {p:ℕ}(I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(D A:M p)
    (cov:D*D.transpose=A*A.transpose+1)(u:Vec p):
    factorBox D I u=Fbox I A u:=by
  have g:D*D.transpose=A*A.transpose+Matrix.diagonal (fun _:Fin p=>(1:ℝ)^2):=by simpa using cov
  rw [factorBox_as_mixture D A (σ:=1) (by norm_num) g I hi, Fbox,markAvg_mixture]
  simp only [one_mul,div_one,id_eq,preimage_id_eq]
  unfold mixtureBox markedMixture derivProduct
  simp [gd]

theorem price_actual_factor {p:ℕ}(I:Fin (p+1)→Set ℝ)(hi:∀i,MeasurableSet (I i))(A B:M (p+1))(u:Vec (p+1))
    (D:ℝ→M (p+1))(cov:∀t,D t*(D t).transpose=(A+t • B)*(A+t • B).transpose+1):
    HasDerivAt (fun t=>factorBox (D t) I u)
      ((∑i,∑j,(B*A.transpose+A*B.transpose) i j*ddWord (factorBox (D 0) I) [i,j] u)/2) 0:=by
  have base:factorBox (D 0) I=Fbox I A:=funext (factor_Fbox I hi _ _ (by simpa using cov 0))
  rw [base];simp_rw [factor_Fbox I hi _ _ (cov _)]
  exact box_price I hi A B u
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.price_actual_factor
