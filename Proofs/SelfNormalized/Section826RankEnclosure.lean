import SelfNormalized.Section826TailMatrix
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (momentBound standardRows correl spectralBounds liftGap)
variable [NeZero p] {M κ U b ρ η D:ℝ}

def lowerPrediction (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (ν:ProbabilityMeasure ℝ) (x:Rows n p) (t:ℝ):ℝ:=
  predictionBox n w χ (inset n (chartWidth x t)) ν x

def upperPrediction (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (ν:ProbabilityMeasure ℝ) (x:Rows n p) (t:ℝ):ℝ:=
  predictionBox n w χ (outset n (chartWidth x t)) ν x

def RankEnclosure (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (η C:ℝ) (x:Rows n p):Prop:=
  ∀(ν:ProbabilityMeasure ℝ), ν=runOneLaw ∨ ν=runTwoLaw →
  ∀t∈Icc η (1-η),
    lowerPrediction w χ ν x t-C*sixthWidth x ≤ fittedRankCDF ν x t ∧
    fittedRankCDF ν x t ≤ upperPrediction w χ ν x t+C*sixthWidth x

/-- Simultaneous fixed-dimensional CDF enclosures. No chart, spectral
Fourier budget or exceptional-data hypothesis is assumed. The two predictions
use different numerator widths and are not asserted to coincide. -/
theorem fitted_rank_enclosure (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η):
    ∃(L C:ℝ) (χ:ScatterSpace p→ℝ),0<L ∧ 0<C ∧ ∀n:ℕ, ∀ [NeZero n],
    ∃w:NumSpace p→ℂ,Continuous w ∧ (∀s,‖w s‖≤1) ∧
    let Q:=Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))
    Q.real {x|¬RankEnclosure w χ η C x}≤ L/(n:ℝ)^2 ∧
    Integrable (fun x=>C*sixthWidth x) Q ∧
    (∫x,C*sixthWidth x ∂Q)≤ C*(1+p*M)/(n:ℝ)^2:=by
  obtain ⟨D,H,χ,dp,hn,ready⟩:=(pop_correlation P std hm sp).ready kp up ep
  obtain ⟨S,L,C,spos,lp,cp,sand⟩:=simultaneous_sandwich P gap bp ru hm hn (scatterOrder p)
  obtain ⟨B,bpos,close⟩:=scatter_close P hm dp
  let K:=C+scatterCost p S D
  have kpos:0<K:=add_pos_of_pos_of_nonneg cp (scatterCost_nn p spos.le D)
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  refine ⟨L+B+16*p/η,K,χ,by positivity,kpos,?_⟩
  intro n _
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  obtain ⟨w,wc,wb,h⟩:=sand n
  refine ⟨w,wc,wb,?_⟩
  intro Q
  obtain ⟨i,mu⟩:=sixthWidth_mean (n:=n) P M hm
  refine ⟨?_,i.const_mul _,?_⟩
  · by_cases e:1/(n:ℝ)^2≤η/(16*(p:ℝ))
    · refine le_trans ?_ (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (by positivity:0≤16*(p:ℝ)/η)) (sq_nonneg (n:ℝ)))
      rw [add_div]
      refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans
        (add_le_add h (close n (NeZero.pos _))))
      intro x bad
      by_cases near:‖scatterEntry (normalizedRows x)-correl P‖≤D
      · left
        intro ok
        apply bad
        intro ν law t ht
        obtain ⟨clip,hit,lo,hi⟩:=ready e x near t ht w wc wb
        exact ok ν law t ⟨ep.trans_le ht.1,by linarith [ht.2]⟩ D dp χ
          (chartWidth x t) clip hit lo hi
      exact Or.inr near
    letI:IsProbabilityMeasure Q:=Measure.pi.instIsProbabilityMeasure _
    refine measureReal_le_one.trans ((le_div_iff₀ (by positivity:0<(n:ℝ)^2)).mpr ?_)
    have r:=(div_lt_div_iff₀ (by positivity) (by positivity)).mp (lt_of_not_ge e)
    have z:(n:ℝ)^2≤16*(p:ℝ)/η:=(le_div_iff₀ ep).mpr (by linarith)
    linarith
  rw [integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left mu kpos.le

#print axioms fitted_rank_enclosure

end SelfNormalized.TwoRunBounds
end
