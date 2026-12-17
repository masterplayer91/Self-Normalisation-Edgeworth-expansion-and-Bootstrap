import HybridRawSlice
import MaskWeights
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal ENNReal Classical
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary EmpiricalOrdinary.AnyBand BootstrapInterpolation EmpiricalReservoir
variable {Ω:Type}[MeasurableSpace Ω]

/-- Uniform C^r continuation for the actual mixed iid product of a majority parent
and an arbitrary background. Costs an exponentially small probability and still
uses the same endpoint noise at every interpolation step. -/
theorem true_hybrid_continuation {p:ℕ}[NeZero p](r G:ℕ)(pg:p+1<G){b ρ κ β B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(kp:0<κ)(bet:0<β)(Bp:0<B):
    ∃K:ℝ,0≤K ∧ ∀(I:Type)[Fintype I](μ:I→Measure Ω)[∀i,IsProbabilityMeasure (μ i)](P:Measure Ω)[IsProbabilityMeasure P]
    (a:I→Bool)(S:Set Ω),MeasurableSet S →(∀i,a i=true→μ i=P)→(Fintype.card I:ℝ)≤2*(countM a:ℝ)→β≤P.real S→
    ∀(Y:I→Ω→EV p),(∀i,Measurable (Y i))→∀(Z:Ω→EV p),Measurable Z→∀(c:EV p){h:ℝ},0<h→h≤1→
    κ≤(Fintype.card I:ℝ)*h^2→(Fintype.card I:ℝ)*h^2≤1→(G:ℝ)≤β*(Fintype.card I:ℝ)/8→
    (∀i,a i=true→∀v,Y i v=h • Z v+c)→
    let ν:=(conditional P S).map Z
    (∀ᵐ x ∂ν,∀i,|x i|≤B)→(∀i,∫x,x i ∂ν=0)→
    (∀u:EV p,b≤‖u‖→‖u‖≤2*b→‖charFun ν u‖≤ρ)→
    ∀A:Set (EV p),∀am:MeasurableSet A,
    let Q:=commonNoise p G (4*Real.pi*h/b)
    let f:=step Q (indicatorTest A am)
    let raw:=fun x=>∫v:I→Ω,f.value (x+∑i,Y i (v i)) ∂Measure.pi μ
    ∃F:Test (EV p),(∀x,|raw x-F.value x|≤exp (-β*(Fintype.card I)/8)) ∧ ContDiff ℝ r F.value ∧
       ∀j≤r,∀x,‖iteratedFDeriv ℝ j F.value x‖≤K:=by
  let α:=β*κ/8
  have ap:0<α:=by dsimp [α];positivity
  obtain ⟨K,k0,goodSmooth⟩:=positive_group_test (p:=p) r G pg bp rp rr ap Bp
  refine ⟨K,k0,?_⟩
  intro I _ μ _ P _ a S ms same many pMass Y ym Z zm c h hp hone hlo hhi glarge inc ν supp ctr gap A am Q f raw
  let W:=fun t:I→Bool=>(weight μ (majorSet a S) t).toReal
  let good:=fun t:I→Bool=>0<W t ∧ β*(Fintype.card I)/8<(countM t:ℝ)
  let score:=fun (t:I→Bool)(x:EV p)=>∫v:I→Ω,f.value (x+∑i,Y i (v i)) ∂conditioned μ (majorSet a S) t
  letI(t:I→Bool):IsProbabilityMeasure (conditioned μ (majorSet a S) t):=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure ν:=isProbabilityMeasure_map zm.aemeasurable
  have wp(t:I→Bool):0≤W t:=ENNReal.toReal_nonneg
  have nt:∑t,W t=1:=total_mask_mass μ _ (major_meas a ms)
  have fb(x):0≤f.value x ∧ f.value x≤1:=by
    change 0≤(step Q (indicatorTest A am)).value x ∧ _;rw [step_indicator_probability]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have rob(t:I→Bool)(x):0≤score t x ∧ score t x≤1:=by
    refine ⟨integral_nonneg (fun _=>(fb _).1),?_⟩
    have mi:Measurable (fun v:I→Ω=>x+∑i,Y i (v i)):=by fun_prop
    calc _≤∫_v:I→Ω,(1:ℝ) ∂conditioned μ (majorSet a S) t:=integral_mono (f.integrable_comp _ mi) (integrable_const _) (fun _=>(fb _).2)
         _=1:=by simp
  have mix(x):raw x=∑t,W t*score t x:=mark_integral μ _ (major_meas a ms) _ (f.meas.comp (by fun_prop))
    (C:=1) (fun v=>by rw [Real.norm_eq_abs,abs_of_nonneg (fb _).1];exact (fb _).2)
  have rm(t:I→Bool)(ok:good t):ContDiff ℝ r (score t) ∧ ∀x j,j≤r→‖iteratedFDeriv ℝ j (score t) x‖≤K:=by
    have posW:weight μ (majorSet a S) t≠0:=by intro z;have pos:=ok.1;dsimp only [W] at pos;rw [z] at pos;norm_num at pos
    let Ia:=active t
    have gp:G≤Fintype.card Ia:=by
      have cd:=active_count t
      have gt:=ok.2
      change G≤Fintype.card (active t);rw [cd];exact_mod_cast glarge.trans gt.le
    have actup:Fintype.card Ia≤Fintype.card I:=Fintype.card_subtype_le _
    have u:(Fintype.card Ia:ℝ)*h^2≤1:=(mul_le_mul_of_nonneg_right (by exact_mod_cast actup : (Fintype.card Ia:ℝ)≤Fintype.card I) (sq_nonneg _)).trans hhi
    have lo:α≤(Fintype.card Ia:ℝ)*h^2:=by
      change α≤(Fintype.card (active t):ℝ)*h^2;rw [active_count]
      have le:=mul_le_mul_of_nonneg_right ok.2.le (sq_nonneg h)
      have h2:=mul_le_mul_of_nonneg_left hlo bet.le
      dsimp [α];linarith
    let law:=finiteGroup Ia ν h
    let D:=fun w:inactive t→Ω=>(Fintype.card Ia) • c+∑i:inactive t,Y i (w i)
    let bg:=(background μ a t S).map D
    have dm:Measurable D:=by dsimp [D];fun_prop
    letI:IsProbabilityMeasure bg:=isProbabilityMeasure_map dm.aemeasurable
    have hz:=goodSmooth Ia ν hp hone lo gp u supp ctr gap A am
    have av:=translate_average bg r K (step law f).value hz.1 hz.2
    have eqn:score t=(fun x=>∫w,(step law f).value (x+w) ∂bg):=raw_slice μ P a t S same posW Y ym Z zm h c inc f
    rw [eqn];exact ⟨av.1,fun x j jr=>av.2 j jr x⟩
  have comb:=mask_mixing W wp nt good r score score K 0 k0 le_rfl rob (fun t ok=>⟨rob t,(rm t ok).1,(rm t ok).2,by simp⟩)
  let F:=fun x=>∑t,W t*(@ite ℝ (good t) (Classical.propDecidable _) (score t x) 0)
  have tail:∑t, (if good t then 0 else W t)≤exp (-β*(Fintype.card I)/8):=by
    have all:=majority_count μ P a S ms bet.le pMass same many
    rw [←neg_mul] at all
    apply le_trans _ all;apply sum_le_sum;intro t _
    by_cases z:0<W t
    · by_cases lo:β*(Fintype.card I)/8<(countM t:ℝ)
      · simp only [good,z,lo,and_self,if_true,not_le.mpr lo,if_false,le_refl]
      · simp only [good,z,lo,and_false,if_false,le_of_not_gt lo,if_true,le_refl,W]
    · have zero:W t=0:=le_antisymm (le_of_not_gt z) (wp t)
      change _ ≤ (if _ then W t else 0);simp [good,z,zero]
  let out:Test (EV p):={value:=F,meas:=comb.2.1.continuous.measurable,bounded:=⟨1,fun y=>by rw [abs_of_nonneg (comb.1 y).1];exact (comb.1 y).2⟩}
  refine ⟨out,?_,comb.2.1,fun j jr x=>comb.2.2.1 x j jr⟩
  intro x;change |raw x-F x|≤_;rw [mix x]
  apply (comb.2.2.2 x).trans
  rw [zero_add]
  apply le_trans _ tail
  apply sum_le_sum;intro t _;by_cases z:good t <;>simp [z]
end SelfNormalized.OrdinaryCLT
