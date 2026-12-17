import MixedScoreIntegral
import SupCoordinateTests
import ConcreteFaceReservoir
open MeasureTheory ProbabilityTheory Finset Real Set
open scoped NNReal Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open BootstrapInterpolation EmpiricalOrdinary EmpiricalReservoir
variable {Ω:Type}[MeasurableSpace Ω]
def ScoreCore {p:ℕ}(P:Measure Ω)[IsProbabilityMeasure P](X:Ω→EV p)(β B vmin:ℝ):Prop:=
  ∃S:Set Ω,MeasurableSet S ∧ β≤P.real S ∧ ∃c:EV p,coreProperty ((conditional P S).map (fun v=>X v-c)) B vmin

/-- The two eligible latent laws can be atomic and their raw score maps can
be noninjective. Whichever supplies the majority controls the actual mixture. -/
theorem mixed_score_core {p:ℕ}[NeZero p](r G:ℕ)(pg:p+1<G){β B vmin:ℝ}(bet:0<β)(Bp:0<B)(lp:0<vmin):
    ∃b H:ℝ,0<b ∧ 0≤H ∧ ∀(P Q:Measure Ω)[IsProbabilityMeasure P][IsProbabilityMeasure Q]
    (X Z:Ω→EV p)(mx:Measurable X)(mz:Measurable Z),ScoreCore P X β B vmin→ScoreCore Q Z β B vmin→
    ∀(m j:ℕ),j≤m→∀{h:ℝ},0<h→h≤1→ 1/2≤(m:ℝ)*h^2→(m:ℝ)*h^2≤1→(G:ℝ)≤β*m/8→∀(A:Set (EV p))(ma:MeasurableSet A),
    let D:=P.map (fun v=>h • X v)
    let M:=Q.map (fun v=>h • Z v)
    letI:IsProbabilityMeasure D:=isProbabilityMeasure_map (measurable_const.smul mx).aemeasurable
    letI:IsProbabilityMeasure M:=isProbabilityMeasure_map (measurable_const.smul mz).aemeasurable
    let f:=step (commonNoise p G (4*Real.pi*h/b)) (indicatorTest A ma)
    ∃F:Test (EV p),(∀x,|(mixed D M m j f).value x-F.value x|≤exp (-β*m/8)) ∧
      ContDiff ℝ r F.value ∧ ∀l≤r,∀x,‖iteratedFDeriv ℝ l F.value x‖≤H:=by
  obtain ⟨b,ρ,bp,rp,rr,frequency⟩:=core_frequency (p:=p) Bp lp
  obtain ⟨H,H0,raw⟩:=true_hybrid_continuation (Ω:=Ω) r G pg bp rp rr (by norm_num:0<(1/2:ℝ)) bet Bp
  refine ⟨b,H,bp,H0,?_⟩
  intro P Q _ _ X Z mx mz cx cz m j jm h hp h1 lo hi big A ma D M f
  let I:=Fin j ⊕ Fin (m-j)
  let k:I→Bool:=tagged true false
  let U:Bool→Measure Ω:=fun b=>if b then P else Q
  let T:Bool→Ω→EV p:=fun b=>if b then X else Z
  letI(i:Bool):IsProbabilityMeasure (U i):=by cases i <;>simp [U] <;>infer_instance
  have tm(i):Measurable (T i):=by cases i <;>simp [T,mx,mz]
  have core(i):ScoreCore (U i) (T i) β B vmin:=by cases i <;>simp [U,T,cx,cz]
  have card:Fintype.card I=m:=by dsimp [I];rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin];omega
  obtain ⟨b',many⟩:=choose_majority k
  let a:=fun i:I=>decide (k i=b')
  obtain ⟨S,ms,Mass,c,prop⟩:=core b'
  let L:=(conditional (U b') S).map (fun v=>T b' v-c)
  letI:IsProbabilityMeasure L:=isProbabilityMeasure_map ((tm b').sub measurable_const).aemeasurable
  obtain ⟨supp,ctr⟩:=core_components _ prop
  have eqm(i:I):tagged P Q i=U (k i):=by cases i <;>rfl
  have eqt(i:I):tagged (fun v=>h • X v) (fun v=>h • Z v) i=(fun v=>h • T (k i) v):=by cases i <;>rfl
  have eqa(i:I)(u:a i=true):k i=b':=of_decide_eq_true u
  have mtag(i:I):Measurable (tagged (fun v=>h • X v) (fun v=>h • Z v) i):=by rw [eqt];exact measurable_const.smul (tm _)
  have hit(i:I)(u:a i=true)(v:Ω):tagged (fun v=>h • X v) (fun v=>h • Z v) i v=h • (T b' v-c)+h • c:=by rw [eqt,eqa i u,smul_sub,sub_add_cancel]
  have en:=raw I (tagged P Q) (U b') a S ms (fun i u=>(eqm i).trans (congrArg U (eqa i u)))
    (by exact_mod_cast many) Mass _ mtag _ ((tm _).sub measurable_const) (h • c) hp h1 (by rwa [card]) (by rwa [card]) (by rwa [card])
    hit supp ctr (frequency L prop) A ma
  rw [card] at en
  obtain ⟨F,err,sm,bd⟩:=en
  refine ⟨F,?_,sm,bd⟩
  intro x
  have eqn:=mixed_score_integral P Q (fun v=>h • X v) (fun v=>h • Z v) (measurable_const.smul mx) (measurable_const.smul mz) f m j x
  exact eqn ▸ err x
end SelfNormalized.OrdinaryCLT
