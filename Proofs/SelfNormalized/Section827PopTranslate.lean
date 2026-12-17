import SelfNormalized.Section827PopIntegrated
import SelfNormalized.Section826WeightSynthesis
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable {μ:Measure (RankPlane p)} {g:RankPlane p→ℂ}

def translate (y:RankPlane p) (g:RankPlane p→ℂ) (z:RankPlane p):ℂ:=
    g z * Complex.exp (↑(planePair z y)*Complex.I)

theorem translation (y:RankPlane p) (wt:spectralWeight μ a m n U g):
    spectralWeight μ a m n U (translate y g):=by
  obtain ⟨gm,gi,gb,gs⟩:=wt
  have eq (z):‖translate y g z‖=‖g z‖:=by simp [translate,Complex.norm_exp_ofReal_mul_I]
  refine ⟨gm.mul (by unfold planePair;fun_prop),?_⟩
  simp_rw [eq];exact ⟨gi,gb,gs⟩

theorem shifted (y w:RankPlane p):
    synthesis μ (translate y g) w=synthesis μ g (w+y):=by
  unfold synthesis
  apply integral_congr_ae
  filter_upwards with z
  have h:planePair z (w+y)=planePair z y+planePair z w:=by
    simp only [planePair,Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  rw [h,Complex.ofReal_add,add_mul,Complex.exp_add,translate,mul_assoc]

variable [NeZero p]

theorem synthesis_error [SigmaFinite μ] [NeZero n] (std:standardRows P) (hm:momentBound P 3 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (ap:0<a) (ad:a≤damping b ρ) (un:0≤U) (wt:spectralWeight μ a m n U g) (y:RankPlane p) :
    Integrable (fun x=>synthesis μ g (point x+y)) (sample P n) ∧
    Integrable (fun z=>translate y g z*approx P n z) μ ∧
    ‖(∫x,synthesis μ g (point x+y) ∂sample P n)-(∫z,translate y g z*approx P n z ∂μ)‖ ≤
      (bill P a/(n:ℝ)^2) * (U*(expCost a m+1)):=by
  have h:=translation y wt
  obtain ⟨i,b⟩:=integrated std hm gap bp ru ap ad un h
  obtain ⟨f,e⟩:=point_fubini P h
  simp_rw [shifted] at f e
  have j:Integrable (fun z=>translate y g z*actual P n z^n) μ:=by
    refine (weight_int h).norm.mono' (h.1.mul ((actual_meas P n).pow_const _)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (phi_bound (P:Measure (Fin p→ℝ)) (fun x=>lin n z x+quad n z x)))
  have eq: (fun z=>translate y g z*approx P n z)=(fun z=>translate y g z*actual P n z^n-
      translate y g z*error P n z):=by
    funext z; unfold error;ring
  rw [eq,e,integral_sub j i,sub_sub_cancel]
  exact ⟨f,j.sub i,(norm_integral_le_integral_norm _).trans b⟩

#print axioms synthesis_error
end SelfNormalized.TwoRunBounds.Pop
end
