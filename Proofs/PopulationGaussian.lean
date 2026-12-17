import MixedTensor

open MeasureTheory ProbabilityTheory Set Real Filter Metric
open scoped BigOperators Topology Matrix
noncomputable section
namespace SelfNormalized.GrowingGaussian
open Specification OperatorCylinder Experiments

theorem population_precision {p:ℕ} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {κ K:ℝ} (hk:0<κ) (hK:0<K) (stand:standardRows P) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑k,A i k*A j k)=correl P i j) :
    let R:=A*A.transpose
    R⁻¹*R=1 ∧ (∀i j,R⁻¹ i j=R⁻¹ j i) ∧
    (∀x:Vec p,K⁻¹*qsize x≤GaussianOrthant.bil (R⁻¹ : Matrix (Fin p) (Fin p) ℝ) x x) ∧
    (∀i j,|R i j|≤1) ∧
    (∀z:Vec p,κ*(∑i,(z i)^2)≤dotProduct z (R.mulVec z)) := by
  intro R
  have eq : R=correl P := by ext i j;exact fac i j
  have sym (i j:Fin p) : R i j=R j i := by rw [eq];simp [correl,mul_comm]
  have lo (z:Vec p) : κ*(∑i,z i^2)≤GaussianOrthant.bil R z z := by
    simpa [GaussianOrthant.bil,eq,mul_assoc] using (sp z).1
  have hi (z:Vec p) : GaussianOrthant.bil R z z≤K*(∑i,z i^2) := by
    simpa [GaussianOrthant.bil,eq,mul_assoc] using (sp z).2
  obtain ⟨iv,hs,lh,_⟩:=GaussianOrthant.covariance_precision_bounds R sym hk hK lo hi
  have diag (i:Fin p) : (∑k,(A i k)^2)=1 := by simpa only [pow_two] using (fac i i).trans (stand i).2
  have cor (i j:Fin p):|R i j|≤1 := by
    have h:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ (A i) (A j)
    rw [diag i,diag j,one_mul] at h
    change |∑k,A i k*A j k|≤1
    nlinarith [sq_abs (∑k,A i k*A j k)]
  refine ⟨iv,hs,lh,cor,fun z=>?_⟩
  simpa only [GaussianOrthant.bil,Matrix.mulVec,dotProduct,Finset.mul_sum] using lo z

/-- The growing-order Gaussian derivative bound with exactly the population
standardization, spectral bounds, arbitrary Gram factor and rectangle used
in the formal statement of the two Edgeworth theorems. -/
theorem population_gaussian_tensor {p:ℕ} (hp:0<p) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {κ K:ℝ} (hk:0<κ) (hK:0<K) (stand:standardRows P) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑k,A i k*A j k)=correl P i j) {B:Set (Vec p)} (rect:isRectangle B) (a b:ℕ) :
    let F:=gaussianBoundary A B
    let C:=max 1 ((sqrt κ*safeRadius (ell p))⁻¹)
    tensorMass F a b ≤ exp 4*sqrt (F 0)*((a+2*b).factorial:ℝ)*C^(a+2*b) := by
  rcases rect with ⟨I,hI,rfl⟩
  have eq:{x:Vec p|∀i,x i∈I i}=Set.univ.pi I := by ext x;simp
  rw [eq]
  obtain ⟨iv,hs,lh,co,lower⟩:=population_precision P A hk hK stand sp fac
  simpa only [mul_comm (exp 4),ell] using gaussianBoundary_mixed_localized hp A _ hs iv (inv_pos.2 hK)
    lh co hk lower I (fun i=>(hI i).measurableSet) a b

theorem population_word_perm {p:ℕ} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {κ K:ℝ} (hk:0<κ) (hK:0<K) (stand:standardRows P) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑k,A i k*A j k)=correl P i j) {B:Set (Vec p)} (rect:isRectangle B) {w w':List (Slot p)}
    (perm:List.Perm w w') :
    evalWord (gaussianBoundary A B) w 0=evalWord (gaussianBoundary A B) w' 0 := by
  obtain ⟨iv,hs,lh,co,lower⟩:=population_precision P A hk hK stand sp fac
  obtain ⟨I,hI,rfl⟩:=rect
  apply boundary_word_perm A _ iv (inv_pos.2 hK) lh _ perm
  convert MeasurableSet.univ_pi (fun i=>(hI i).measurableSet) using 1
  ext x;simp

end SelfNormalized.GrowingGaussian
