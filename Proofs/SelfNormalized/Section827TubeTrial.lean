import SelfNormalized.Section827JoinTheorem
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}


open SelfNormalized.Specification (correl spectralBounds)
variable [NeZero p] [NeZero n] {T D C H B η V κ:ℝ} {k:ℕ}
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p} {g f:RankPlane p→ℂ}


def markedCF (P:RowLaw p) (n:ℕ) (z:RankPlane p):ℂ:=
  ∫x,(sixthWidth x:ℂ)*Complex.exp ((planePair z (point x):ℂ)*Complex.I) ∂sample P n

theorem marked_meas (P:RowLaw p) (n:ℕ):Measurable (markedCF P n):=by
  have m:Measurable (fun y:RankPlane p×Rows n p=>
      (sixthWidth y.2:ℂ)*Complex.exp ((planePair y.1 (point y.2):ℂ)*Complex.I)):=by
    unfold planePair point rawFeature sixthWidth
    fun_prop
  exact m.stronglyMeasurable.integral_prod_right'.measurable

theorem weighted_trial (hm:momentBound P 6 M) (wt:spectralWeight volume a m n U g)
    (y:RankPlane p) :
    Integrable (fun x=>sixthWidth x*(synthesis volume g (point x+y)).re) (sample P n) ∧
    (∫x,sixthWidth x*(synthesis volume g (point x+y)).re ∂sample P n)=
      (∫z,translate y g z*markedCF P n z).re:=by
  let G:=translate y g
  have w':=translation y wt
  let F:=fun (x:Rows n p) z=>G z*((sixthWidth x:ℂ)*Complex.exp ((planePair z (point x):ℂ)*Complex.I))
  have mm:Measurable (Function.uncurry F):=by
    unfold Function.uncurry F
    refine (w'.1.comp measurable_snd).mul ?_
    unfold planePair point rawFeature sixthWidth
    fun_prop
  have i:Integrable (Function.uncurry F) ((sample P n).prod volume):=by
    refine ((sixthWidth_mean P M hm).1.mul_prod (weight_int w').norm).mono' mm.aestronglyMeasurable ?_
    filter_upwards with u
    simp only [Function.uncurry,F,norm_mul,Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sixthWidth_pos u.1),mul_one,G]
    exact le_of_eq (mul_comm ..)
  have e (x:Rows n p):(∫z,F x z)=(sixthWidth x:ℂ)*synthesis volume g (point x+y):=by
    rw [←shifted]
    unfold synthesis
    rw [←integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z=>mul_left_comm ..)
  have e' (x:Rows n p):RCLike.re (∫z,F x z)=
      sixthWidth x*(synthesis volume g (point x+y)).re:=by
    rw [e,RCLike.re_to_complex,Complex.re_ofReal_mul]
  have eq:(∫x,∫z,F x z ∂volume ∂sample P n)=∫z,G z*markedCF P n z:=by
    refine (integral_integral_swap i).trans ?_
    apply integral_congr_ae
    filter_upwards with z
    exact integral_const_mul ..
  simp_rw [←e']
  exact ⟨i.integral_prod_left.re,(integral_re i.integral_prod_left).trans (congrArg Complex.re eq)⟩

theorem weighted_profile (hm:momentBound P 6 M) (hn:0≤H) (hf:SmoothBand 4 k n H f)
    (wt:spectralWeight volume a m n U (scatterWeight 4 n f)) (y:RankPlane p):
    Integrable (fun x=>sixthWidth x*trial y f x) (sample P n) ∧
    (∫x,sixthWidth x*trial y f x ∂sample P n)=(∫z,translate y (scatterWeight 4 n f) z*markedCF P n z).re:=by
  have h:=weighted_trial hm wt y
  simp_rw [smoothBand_synthesis hn hf] at h
  exact h

#print axioms weighted_profile

end SelfNormalized.TwoRunBounds.Pop
end
