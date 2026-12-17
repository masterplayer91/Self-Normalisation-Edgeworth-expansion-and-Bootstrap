import ProjectedContour
import ContourSources
section
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Specification SelfNormalized.ProjectionDisk SelfNormalized.Experiments

theorem signed_load_energy {p k} (I:Finset (Fin p)) (j:Fin k→Fin p) (inj:Function.Injective j)
    (mem:∀i,j i∈I) (sgn ξ:Vec k) (sg:∀i,sgn i*sgn i=1) (h:ℝ) :
    (∑l∈I,(arraySource ξ (loadingN j sgn h) l)^2) = h^2*(∑i,(ξ i)^2) := by
  classical
  have point (l:Fin p) : (arraySource ξ (loadingN j sgn h) l)^2=
      ∑i:Fin k, if j i=l then (ξ i*sgn i*h)^2 else 0 := by
    by_cases exists_ : ∃i,j i=l
    · obtain ⟨i,rfl⟩:=exists_
      simp [arraySource,loadingN,coordinateLoad,inj.eq_iff,mul_ite,mul_assoc]
    · simp [arraySource,loadingN,coordinateLoad,fun i=>not_exists.mp exists_ i]
  simp_rw [point]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  simp only [Finset.sum_ite_eq,mem i,if_true]
  have u:=sg i
  calc
    (ξ i*sgn i*h)^2=h^2*(ξ i)^2*(sgn i*sgn i):=by ring
    _=_:=by rw [u,mul_one]

/-- The normalizer exponent is the actual Gaussian contraction of the
population row covariance associated to the linear load. -/
theorem real_loaded_quadratic {p k} (P:RowLaw p) (I:Finset (Fin p)) (B:Fin k→Fin p→ℝ) (n:ℕ) (a:Vec k) :
    realGaussianQuadratic P I (arraySource a B) n=GaussianOrthant.bil (loadedCovariance P I B n) a a := by
  have e:=load_gaussian P I B n (fun i=>(a i:ℂ))
  apply Complex.ofReal_injective
  unfold GaussianOrthant.bil realGaussianQuadratic
  push_cast
  convert e using 1
  · unfold gaussianQuadratic
    have f:(fun l:Fin p=>∑i,(a i:ℂ)*(B i l:ℂ))=contractedSource (fun i=>(a i:ℂ)) B:=rfl
    simp only [arraySource,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,contractedSource]
  · apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;ring
end SelfNormalized.CutProjection
end
end
