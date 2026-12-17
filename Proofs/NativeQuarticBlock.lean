import NativePureMask
import QuarticCoreGroup
import PrepivotQuarticWindows
open MeasureTheory ProbabilityTheory Real Set Finset Filter Function
open scoped BigOperators NNReal ContDiff Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments EmpiricalOrdinary EmpiricalOrdinary.AnyBand OrdinaryCLT PolynomialBandShift BootstrapInterpolation Specification
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]

/-- Full original or fitted observation block for the translated physical event.
Only standard second moments and a finite characteristic-function window are
used to regularize the rank chart. The approximation is in the physical shift
variables, in which no inverse powers of the sample scale are needed. -/
theorem native_observation_block {p k d:ℕ}[NeZero k](F:Frame p k d)
    {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][CompleteSpace Θ][ProperSpace Θ]
    (r N G:ℕ)(rp:1≤r)(gN:k+1<G){b ρ:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1)
    (g0:(EV k)×Θ→EV k)(sd:ContDiff ℝ (r+1:ℕ) g0)(L:ℝ≥0)(gl:LipschitzWith L g0)
    {M R δ:ℝ}(mp:0≤M)(dp:0<δ)(bound:∀x,‖g0 x‖≤M)(cut:∀x,R<‖x‖→g0 x=0)
    (sm:δ*((L:ℝ)+M)≤1/2)(cert:OperatorCert g0 (r+1:ℕ) δ):
    ∃H D:ℝ,0≤H ∧ 0≤D ∧ ∀ᶠ n:ℕ in atTop, ∀(m:ℕ),n≤4*m→m≤n→
    ∀(P:RowLaw p),standardRows P→localBand F P b ((n:ℝ)^9) ρ →
    ∀(t:Θ)(D₀:EV k→L[ℝ](EV k)),‖D₀‖≤1→
    ∀(q:Fin N→(EV k→L[ℝ]ℝ))(v:Fin N→EV k),(∀j,‖q j‖≤1)→(∀j,‖v j‖≤1)→(∀j,q j (v j)=1)→
    ∀(U:OperatorFrozenFit E k N D₀ δ)(J:EV k→L[ℝ]E)(A:Set E)(am:MeasurableSet A),
    (∀s z,s+J z∈A ↔ z∈U.region (fun y=>g0 (y,t)) q s) →
    ∀{h:ℝ},0<h→(n:ℝ)*h^2=1→
    let Y:=fun x=>J (h • rawLift F x)
    let P' := (P:Measure (V p)).map Y
    letI : IsProbabilityMeasure P' := isProbabilityMeasure_map
      (J.continuous.measurable.comp (measurable_const.smul ((EuclideanSpace.measurableEquiv (Fin k)).symm.measurable.comp
      (measurable_pi_lambda _ (fun i=>meas_feature F i))))).aemeasurable
    RegularApprox r (D/(n:ℝ)^6) H ((step P')^[m] (indicatorTest A am)):=by
  obtain ⟨K,B,u,kp,Bp,up,ul,core⟩:=native_window_core F r0 r1
  have sp:0<sqrt (k:ℝ)*b:=mul_pos (sqrt_pos.mpr (by exact_mod_cast NeZero.pos k)) bp
  obtain ⟨H,D,hp,dd,trial⟩:=compact_group_fitted (E:=E) r N G rp gN sp up ul (by norm_num:0<(1/64:ℝ)) Bp g0 sd L gl mp dp bound cut sm cert
  obtain ⟨tailC,vp,dec⟩:=absorb_exp 6 (show 0<(1/64:ℝ) by norm_num)
  refine ⟨H,D+tailC,hp,add_nonneg dd vp.le,?_⟩
  filter_upwards [eventually_ge_atTop (max (64*G+1) (Nat.ceil (2*(sqrt (k:ℝ)*b))+1))] with n big
  intro m large small P std gap t D₀ dn q v qn vn qv U J A am geometry h hs nh Y P'
  letI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  let S:Set (V p):={x|‖x‖≤K}
  have ms:MeasurableSet S:=measurableSet_le measurable_id.norm measurable_const
  obtain ⟨mass,supp,cen,win⟩:=core P std b _ gap
  let μ:Measure (V p):=P
  let Q:=conditional μ S
  let ν:=centeredLiftLaw F Q
  have rm:Measurable (rawLift F):=(EuclideanSpace.measurableEquiv (Fin k)).symm.measurable.comp
    (measurable_pi_lambda _ (fun i=>meas_feature F i))
  have ym:Measurable Y:=J.continuous.measurable.comp (measurable_const.smul rm)
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have n1:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  have n9:(n:ℝ)≤(n:ℝ)^9:=le_self_pow₀ n1 (by norm_num)
  have rad:2*(sqrt (k:ℝ)*b)≤(n:ℝ)^9:=(Nat.le_ceil _).trans ((show (⌈2*(sqrt (k:ℝ)*b)⌉₊:ℝ)≤n by exact_mod_cast (show ⌈2*(sqrt (k:ℝ)*b)⌉₊≤n by omega)).trans n9)
  have bigR:(n:ℝ)≤4*m:=by exact_mod_cast large
  have jet:=regular_pure_mask μ Y ym m r A am S ms (by norm_num:0≤(1/2:ℝ)) mass hp (show 0≤D/(n:ℝ)^7 by positivity) (by
    intro I _ count bI
    have low:(1/64:ℝ)*n≤Fintype.card I:=by linarith only [count,bigR]
    have gg:G≤Fintype.card I:=by
      have gn:(64:ℝ)*G≤n:=by exact_mod_cast (show 64*G≤n by omega)
      exact_mod_cast (show (G:ℝ)≤Fintype.card I by linarith only [gn,low])
    obtain ⟨g,gb,gd,gj,ge⟩:=trial t D₀ dn n I ν hs nh low gg (bI.trans small) rad supp cen win q v qn vn qv U
    let c:=(Fintype.card I) • J (h • meanVec F Q)
    refine ⟨fun s=>g (c+s),fun s=>gb _,gd.comp (contDiff_const.add contDiff_id),?_,?_⟩
    · intro j jr s;rw [iteratedFDeriv_comp_add_left];exact gj j jr _
    · intro s;rw [group_image_event F Q I h J A am s]
      have eq:{z:EV k|c+s+J z∈A}=U.region (fun y=>g0 (y,t)) q (c+s):=Set.ext (fun z=>geometry (c+s) z)
      change |(finiteGroup I ν h).real {z|c+s+J z∈A}-g (c+s)|≤_
      rw [eq];exact ge _)
  obtain ⟨g,err,smooth,derivs⟩:=jet
  refine ⟨g,fun s=>(err s).trans ?_,smooth,derivs⟩
  have pw:(n:ℝ)^6≤(n:ℝ)^7:=by rw [pow_succ];exact le_mul_of_one_le_right (by positivity) n1
  have e:exp (-((1/2:ℝ)*m)/8)≤tailC/(n:ℝ)^6:=by
    apply (Real.exp_le_exp.mpr (show -((1/2:ℝ)*m)/8≤-((1/64:ℝ)*n) by linarith only [bigR])).trans
    rw [le_div_iff₀ (pow_pos np _),mul_comm];exact dec np.le
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left dd (pow_pos np _) pw) e

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.native_observation_block
