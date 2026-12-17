import PrepivotOuterLaw
import EmpiricalSixthWidth

open MeasureTheory Set Real Filter
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification

/-- Price computed directly from the original rows. Centering and empirical
standardization on a fixed regular-coordinate interval only change constants. -/
def sixthPrice {n p:ℕ} (x:Rows n p) : ℝ := (1+samplePower x 6)/(n:ℝ)^2

theorem sixthPrice_pos {n p:ℕ}[NeZero n](x:Rows n p):0<sixthPrice x:=by
  have h:0≤samplePower x 6:=by unfold samplePower;positivity
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  unfold sixthPrice;positivity

theorem sixthPrice_tail {n p:ℕ}[NeZero n](P:RowLaw p){M δ:ℝ}(mom:momentBound P 6 M)(dp:0<δ):
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    μ.real {x:Rows n p|δ≤sixthPrice x}≤((1+(p:ℝ)*M)/δ)/(n:ℝ)^2:=by
  intro μ
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  obtain ⟨intl,bd⟩:=integrated_samplePower (n:=n) P mom
  have calcI:(∫x,sixthPrice x ∂μ)≤(1+(p:ℝ)*M)/(n:ℝ)^2:=by
    unfold sixthPrice;rw [integral_div,integral_add (integrable_const _) intl,integral_const,measureReal_univ_eq_one,one_smul]
    exact div_le_div_of_nonneg_right (add_le_add_left bd _) (sq_nonneg _)
  have tail:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun x:Rows n p=>sixthPrice x)
    (ae_of_all _ fun x=>(sixthPrice_pos x).le) (((integrable_const _).add intl).div_const _) δ
  apply ((le_div_iff₀ dp).2 (by simpa only [mul_comm δ] using tail.trans calcI)).trans_eq
  ring

def sixthRankWidth (C:ℝ):ℝ:=32*(1+C+C^2)

/-- All local inversion centres are inside the central Gaussian coordinate
chart once the same-sample sixth price is sufficiently small. -/
theorem sixth_rank_gate {η C:ℝ}(ep:0<η)(cp:0≤C):∃δ:ℝ,0<δ ∧ ∀J:ℝ,0≤J→J≤δ→
    C*sqrt J≤min (1/8) (η/16) ∧ C*J≤η/16 ∧ sixthRankWidth C*J≤η/16:=by
  let V:=min (1/8:ℝ) (η/16)
  have vp:0<V:=lt_min (by norm_num) (by positivity)
  have wp:0<sixthRankWidth C:=by unfold sixthRankWidth;positivity
  let L:=V/(1+C)
  have lp:0<L:=by dsimp only [L];positivity
  let δ:=min (L^2) (η/(16*(1+C+sixthRankWidth C)))
  have dp:0<δ:=lt_min (sq_pos_of_pos lp) (by positivity)
  refine ⟨δ,dp,?_⟩;intro J jp jd
  have le:J≤L^2:=jd.trans (min_le_left ..)
  have sr:sqrt J≤L:=(sqrt_le_iff).mpr ⟨lp.le,le⟩
  have ju:J≤η/(16*(1+C+sixthRankWidth C)):=jd.trans (min_le_right ..)
  have uu:16*(1+C+sixthRankWidth C)*J≤η:=by linarith only [(le_div_iff₀ (by positivity)).mp ju,mul_comm J (16*(1+C+sixthRankWidth C))]
  have cl:(1+C)*L=V:=by dsimp only [L];field_simp
  constructor
  · calc C*sqrt J≤(1+C)*L:=mul_le_mul (by linarith) sr (sqrt_nonneg _) (by linarith)
         _=V:=cl
  · exact ⟨by nlinarith only [uu,mul_nonneg wp.le jp,jp],by nlinarith only [uu,mul_nonneg cp jp,jp]⟩

/-- One object describes a signed coefficient in Gaussian probability units.
`D` already includes n⁻¹. Its size and level derivative may depend on x. -/
structure ScaledRankChart (D:ℝ→ℝ) (η u:ℝ) : Prop where
  size : ∀t∈Icc (η/2) (1-η/2), |D t|≤u
  variation : ∀s∈Icc (η/2) (1-η/2),∀t∈Icc (η/2) (1-η/2), |D s-D t|≤u*|s-t|
  smooth : ContinuousOn D (Icc (η/2) (1-η/2))

private theorem inside_half_window {u w t η a:ℝ} (ep:0<η)(al:η≤a)(au:a≤1-η)
    (up:u≤η/16)(wp:w≤η/16)(dt:|t-a|≤2*u+w):t∈Icc (η/2) (1-η/2):=by
  exact ⟨by linarith only [al,ep,up,wp,(abs_le.mp dt).1],by linarith only [au,ep,up,wp,(abs_le.mp dt).2]⟩

/-- Exact empirical lower and upper acceptance brackets with a random
width, including ties in each finite empirical experiment. -/
theorem sixth_two_rank_brackets {n p:ℕ}[NeZero n][NeZero p](x:Rows n p)(G:ℝ→ℝ)(mg:StrictMonoOn G (Ici 0))(A B:ℝ→ℝ)
    {a η C J:ℝ}(ep:0<η)(ac:a∈Icc η (1-η))(cp:0≤C)(jp:0<J)
    (small:C*sqrt J≤min (1/8) (η/16) ∧ C*J≤η/16 ∧ sixthRankWidth C*J≤η/16)
    (ach:ScaledRankChart A η (C*sqrt J))(bch:ScaledRankChart B η (C*sqrt J))
    (raw:∀t∈Icc (η/2) (1-η/2),|fittedCubeCDF x G t-(t+A t)|≤C*J)
    (outer:∀t∈Icc (η/2) (1-η/2),|empirical x {y|empiricalRank y≤t}-(t+B t)|≤C*J):
    let H:=G (maximum .absolute x)
    let T:=a-A a-B a
    (H≤T-sixthRankWidth C*J → prepivot x a) ∧ (prepivot x a → H<T+sixthRankWidth C*J):=by
  intro H T
  let f:=fittedCubeCDF x G
  let u:=C*sqrt J
  let w:=sixthRankWidth C*J
  have up:0≤u:=mul_nonneg cp (sqrt_nonneg _)
  have wp:0<w:=by dsimp [w,sixthRankWidth];positivity
  have int:a∈Icc (η/2) (1-η/2):=⟨by linarith only [ac.1,ep],by linarith only [ac.2,ep]⟩
  have ar:|A a|≤u:=ach.size a int;have br:|B a|≤u:=bch.size a int
  have al:η≤a:=ac.1;have au:a≤1-η:=ac.2
  have lip:u≤η/16:=small.1.trans (min_le_right ..)
  have bud:16*(C*J+C*J+u^2)≤w:=by
    dsimp only [u,w,sixthRankWidth];rw [mul_pow,sq_sqrt jp.le];nlinarith only [jp,sq_nonneg C,mul_nonneg (sq_nonneg C) jp.le]
  have ix:∀j∈({(-1:ℝ),1}:Finset ℝ),let t:=a-A a-B a+j*w
      t∈Icc (η/2) (1-η/2) ∧ f t∈Ioo (η/2) (1-η/2):=by
    intro j hj t
    have h:|j*w|≤w:=by simp only [Finset.mem_insert,Finset.mem_singleton] at hj;rcases hj with rfl|rfl <;> simp [abs_of_pos wp]
    have dt:|t-a|≤2*u+w:=by dsimp only [t];exact abs_le.mpr ⟨by linarith only [(abs_le.mp ar).1,(abs_le.mp ar).2,(abs_le.mp br).1,(abs_le.mp br).2,(abs_le.mp h).1],by linarith only [(abs_le.mp ar).1,(abs_le.mp br).1,(abs_le.mp h).2]⟩
    have wt:w≤η/16:=small.2.2
    have it:=inside_half_window ep al au lip wt dt
    have dr:=abs_le.mp (raw t it);have AT:(-u≤A t ∧ A t≤u):=abs_le.mp (ach.size t it)
    change -(C*J)≤f t-(t+A t) ∧ f t-(t+A t)≤C*J at dr
    refine ⟨it,?_⟩
    exact ⟨by linarith only [dr.1,AT.1,(abs_le.mp dt).1,al,lip,wt,ep,small.2.1],by linarith only [dr.2,AT.2,(abs_le.mp dt).2,au,lip,wt,ep,small.2.1]⟩
  have inv:=two_cdf_composition (fun i:Fin n→Fin n=>empiricalRank (selected x i)) f A B
    (fittedCubeCDF_mono x _) (H:=H) up (small.1.trans (min_le_left ..)) (mul_nonneg cp jp.le) (mul_nonneg cp jp.le) wp bud ar br
    (fun t ht=>⟨raw t ht,ach.variation t ht a int⟩) outer (fun z hz=>bch.variation z hz a int)
    (fun z hz=>bch.smooth.continuousAt (Icc_mem_nhds hz.1 hz.2)) ix
  have eq:ecdf (fun i:Fin n→Fin n=>empiricalRank (selected x i)) false (f H)<a ↔ prepivot x a:=by
    dsimp only [f,H];rw [fittedCubeCDF_at_observed _ _ mg]
    exact (prepivot_iff_strictRank x a (ep.trans_le ac.1) (by linarith only [ep,ac.2])).symm
  exact ⟨fun hx=>eq.mp (inv.1 hx),fun hx=>inv.2 (eq.mpr hx)⟩

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.sixth_two_rank_brackets
