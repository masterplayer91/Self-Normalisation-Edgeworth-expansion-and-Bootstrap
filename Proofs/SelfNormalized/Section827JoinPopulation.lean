import SelfNormalized.Section827MixFubini
import SelfNormalized.Section827SymmetryTensorEvent
import SelfNormalized.Section827PopMixRecovery
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (momentBound standardRows correl spectralBounds liftGap)
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable [NeZero p] {M κ U b ρ η D B C c K T:ℝ}
variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

variable {x:Rows n p} {V L:ℝ}

namespace Pop

def commonBias (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (a:ℝ) (x:Rows n p):ℝ:=
  (recoveredIntegral (translate (center d₀) (jetBand w χ d₀ (a,0))) x).re-a

def BiasExpansion (P:RowLaw p) (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (d₀:Rows n p) (η L:ℝ):Prop:=
  ∀a∈Icc η (1-η), Integrable (commonBias w χ d₀ a) (sample P n) ∧
  |cdf P n a-a-(∫x,commonBias w χ d₀ a x ∂sample P n)|≤L/(n:ℝ)^2

theorem mean_move [NeZero n] {P:RowLaw p} (hm:momentBound P 6 M) {d₀:Rows n p}
    (wt:spectralWeight volume c m n V (jetBand w χ d₀ (a,0))):
    Integrable (commonBias w χ d₀ a) (sample P n) ∧
    (∫x,commonBias w χ d₀ a x ∂sample P n)=matchedValue P w χ d₀ a-a:=by
  obtain ⟨i,e⟩:=recovered_fubini hm (translation (center d₀) wt)
  have ir:Integrable (fun x=>(recoveredIntegral (translate (center d₀)
    (jetBand w χ d₀ (a,0))) x).re) (sample P n):=i.re
  refine ⟨ir.sub (integrable_const _),?_⟩
  unfold commonBias matchedValue
  rw [integral_sub ir (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,←e]
  simpa only [RCLike.re_to_complex] using congrArg (fun v:ℝ=>v-a) (integral_re i)

theorem fixed_population (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η)
    (dp:0<D) (hn:0≤H) (vp:0<V) (tp:0<T)
    (ready:ChartReady η D H (correl P) χ):
    ∃L:ℝ,0<L ∧ ∀n:ℕ,∀[NeZero n], L<(n:ℝ)^2 →
      ∃d₀:Rows n p,d₀∉badScatter P n D ∧ 1/(n:ℝ)^2≤η/(16*p) ∧
      ∀(w:NumSpace p→ℂ)(K:NumSpace p→ℝ),KernelLaw n T w K → (∀s,w (-s)=w s) →
      JetLip w χ η (mixRate b ρ) V d₀ → BiasExpansion P w χ d₀ η L:=by
  have ap:=damping_pos bp ru
  have mp:=mixRate_pos bp ru
  have md:=mixRate_le bp ru
  obtain ⟨C,cp,tr⟩:=uniform_trial std (third_of_six P M hm) gap bp ru hn (scatterOrder p)
  obtain ⟨B,bpos,close⟩:=scatter_close P hm (show 0<D/3 by positivity)
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  let R:=T+C+(B+16*p/η)
  have rp:0<R:=by unfold R;positivity
  have pos:=slope_pos P ap vp
  let d:=mixRate b ρ
  let J:=(bill P d+mixCost P d)*(V*(expCost d (4*firstOrder p (scatterOrder p+1))+1))
  have jn:0≤J:=by
    have ec:=expCost_pos mp (4*firstOrder p (scatterOrder p+1))
    unfold J d
    exact mul_nonneg (add_nonneg (bill_nn ..) (mixCost_pos hm _).le) (by positivity)
  refine ⟨R+slope P (damping b ρ) V+J,by positivity,?_⟩
  intro n _
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n

  intro large
  have lr:R<(n:ℝ)^2:=by linarith only [pos,jn,large]
  have h:R/(n:ℝ)^2<1:=(div_lt_one (by positivity)).mpr lr
  have small:1/(n:ℝ)^2≤η/(16*(p:ℝ)):=by
    have s:16*(p:ℝ)/η≤R:=by unfold R;linarith
    refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
    linarith [(div_le_iff₀ ep).mp (s.trans lr.le)]
  have z:(sample P n).real (badScatter P n D)≤(B+16*p/η)/(n:ℝ)^2:=
    (close n (NeZero.pos n)).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  have low:(sample P n).real (badScatter P n D)<1:=z.trans_lt (lt_of_le_of_lt
    (div_le_div_of_nonneg_right (by unfold R;linarith) (sq_nonneg (n:ℝ))) h)
  obtain ⟨d₀,hd⟩:∃d₀:Rows n p,d₀∉badScatter P n D:=by
    by_contra! e
    have eq:badScatter P n D=Set.univ:=Set.eq_univ_of_forall e
    rw [eq,measureReal_univ_eq_one] at low
    exact (lt_irrefl _ low)

  refine ⟨d₀,hd,small,?_⟩
  intro w K q sym lip
  have enc:=good_bracket q tp.le dp hd ep ready small (tr n) z
  intro t ht
  obtain ⟨i,move⟩:=mean_move hm (lip.1 _ (jet_in_area ep ht))
  refine ⟨i,?_⟩
  rw [move,sub_sub_sub_cancel_right]
  have lid:=lift_lip mp md lip
  have ce:=centered std (third_of_six P M hm) gap bp ru vp lid ep sym small enc ht
  rw [←even_eq std (third_of_six P M hm) gap bp ru vp lid ep sym ht] at ce
  let g:=translate (center d₀) (jetBand w χ d₀ (t,0))
  have h:=translation (center d₀) (lip.1 _ (jet_in_area ep ht))
  have ev (z:RankPlane p):g (flipNum z)=g z:=by
    have eq:planePair (flipNum z) (center d₀)=planePair z (center d₀):=by
      simp [planePair,flipNum,center]
    unfold g translate jetBand
    rw [eq,scatterWeight_even (boxProfile_even sym _ _) 4 n]
  have e:=integral_compare std hm gap bp ru mp md vp.le h ev (mixCost_pos hm _).le
    (mix_bound std hm gap bp ru)
  have j:|value P w χ d₀ (t,0)-matchedValue P w χ d₀ t|≤J/(n:ℝ)^2:=by
    unfold value matchedValue
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans e
  rw [add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add ce j)


#print axioms fixed_population
end Pop

end SelfNormalized.TwoRunBounds
end
