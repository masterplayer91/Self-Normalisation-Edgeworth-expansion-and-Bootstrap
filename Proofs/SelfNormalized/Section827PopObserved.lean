import SelfNormalized.Section827PopWave
import SelfNormalized.Section825RunSynthesis
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

/-- Joint unweighted point. The scatter component here is the raw second
moment, so use the appropriate translation if a chart is centered. -/
def point (x:Rows n p):RankPlane p:=
  (fun j=>(∑i,rawFeature p 4 j (x i))/√(n:ℝ),
   fun j=>(∑i,rawFeature p 4 j (x i))/(n:ℝ))

theorem plane_pair (x:Rows n p) (z:RankPlane p):
    planePair z (point x)=∑i, (lin n z (x i)+quad n z (x i)):=by
  simp only [planePair,point,lin,quad,Finset.sum_add_distrib]
  congr 1 <;> simp_rw [←mul_div_assoc,Finset.mul_sum,←Finset.sum_div] <;> rw [Finset.sum_comm]

abbrev sample (P:RowLaw p) (n:ℕ):Measure (Rows n p):=
  Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))

theorem point_law (P:RowLaw p) (n:ℕ) (z:RankPlane p):
    phi (sample P n) (fun x=>planePair z (point x))=actual P n z^n:=by
  simp_rw [plane_pair]
  unfold sample actual
  rw [independent_phases _ (fun _:Fin n=>fun x=>lin n z x+quad n z x)]
  simp

variable {μ:Measure (RankPlane p)} {g:RankPlane p→ℂ}

theorem point_fubini [SigmaFinite μ] (P:RowLaw p) (wt:spectralWeight μ a m n U g):
    Integrable (fun x:Rows n p=>synthesis μ g (point x)) (sample P n) ∧
    (∫x,synthesis μ g (point x) ∂sample P n) =
      ∫z,g z*actual P n z^n ∂μ:=by
  let F:=fun (x:Rows n p) z=>g z*Complex.exp ((planePair z (point x):ℂ)*Complex.I)
  have mm:Measurable (Function.uncurry F):=by
    unfold Function.uncurry F
    refine (wt.1.comp measurable_snd).mul ?_
    unfold planePair point rawFeature
    fun_prop
  have i:Integrable (Function.uncurry F) ((sample P n).prod μ):=by
    have j:Integrable (fun u:Rows n p×RankPlane p=>‖g u.2‖) ((sample P n).prod μ):=by
      simpa only [one_mul] using
        (integrable_const (μ:=sample P n) (1:ℝ)).mul_prod (weight_int wt).norm
    refine j.mono' mm.aestronglyMeasurable ?_
    filter_upwards with u
    simp [Function.uncurry,F,norm_mul,Complex.norm_exp_ofReal_mul_I]
  refine ⟨i.integral_prod_left, (integral_integral_swap i).trans ?_⟩
  apply integral_congr_ae
  filter_upwards with z
  rw [←point_law]
  unfold F phi
  rw [integral_const_mul]

#print axioms point_fubini
end SelfNormalized.TwoRunBounds.Pop
end
