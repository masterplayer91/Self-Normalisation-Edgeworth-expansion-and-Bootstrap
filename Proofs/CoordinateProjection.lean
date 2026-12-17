import ProjectedContour
section
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
namespace SelfNormalized.CutProjection
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.ProjectionDisk
open SelfNormalized.OperatorCylinder SelfNormalized.RowCoefficient SelfNormalized.CapFourier
open SelfNormalized.WildFourier

def unitLoad {k} (h:ℝ) (i j:Fin k):ℝ := if i=j then h else 0

theorem coordinate_num {k n} (τ:ℝ) (i:Fin k) (x:Fin n→Vec k) :
    loadedNum Finset.univ (unitLoad (sqrt n)⁻¹) τ i x=iidTotal τ (.inl i) x := by
  simp [loadedNum,unitLoad,realLinear,iidTotal,degree,feature,cutVec,ite_mul,Finset.mul_sum]

theorem coordinate_sq {k n} (τ:ℝ) (i:Fin k) (x:Fin n→Vec k) :
    loadedSc Finset.univ (unitLoad ((sqrt n)⁻¹^2)) τ i x=iidTotal τ (.inr i) x := by
  simp [loadedSc,realMarkTotal,unitLoad,realSquares,iidTotal,degree,feature,cutVec,ite_mul,←Finset.mul_sum]

theorem coordinate_cov {k} (P:RowLaw k) (n:ℕ) :
    loadedCovariance P Finset.univ (unitLoad (sqrt n)⁻¹) n=iidCov P n := by
  funext i j
  simp [loadedCovariance,unitLoad,iidCov,ite_mul,mul_ite,inv_pow]
  rw [←pow_two,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

theorem coordinate_words {k} (P:RowLaw k) (n m:ℕ) (τ:ℝ) :
    loadedMomentTerms P Finset.univ (unitLoad (sqrt n)⁻¹) (unitLoad ((sqrt n)⁻¹^2)) n m τ =
       iidMomentTerms P τ n m := by
  unfold loadedMomentTerms iidMomentTerms
  rw [show loadedNum (n:=n) Finset.univ (unitLoad (sqrt n)⁻¹) τ=fun i=>iidTotal τ (.inl i)
    from funext fun i=>funext (coordinate_num τ i)]
  rw [show loadedSc (n:=n) Finset.univ (unitLoad ((sqrt n)⁻¹^2)) τ=fun i=>iidTotal τ (.inr i)
    from funext fun i=>funext (coordinate_sq τ i)]
  rw [coordinate_cov]

theorem coordinate_tested {k} (P:RowLaw k) (std:standardRows P) (n m:ℕ) (τ:ℝ)
    (A H:Matrix (Fin k) (Fin k) ℝ) (inv:H*(A*A.transpose)=1) {l:ℝ} (hl:0<l)
    (lo:∀x:Vec k,l*qsize x≤GaussianOrthant.bil H x x) (t:Vec k) :
    let C:=loadedMomentTerms P Finset.univ (unitLoad (sqrt n)⁻¹) (unitLoad ((sqrt n)⁻¹^2)) n m τ
    let E:=faceSet Finset.univ (1:Vec k) t
    (C.map (fun u=>u.1*evalWord (gaussianBoundary A E) u.2 0)).sum=testedQm P τ n m A E := by
  intro C E
  change ((loadedMomentTerms _ _ _ _ _ _ _).map _).sum=_
  rw [coordinate_words]
  exact iid_terms_at_face P std τ n m A H inv hl lo _ _ t (by simp)

end SelfNormalized.CutProjection
end
end
