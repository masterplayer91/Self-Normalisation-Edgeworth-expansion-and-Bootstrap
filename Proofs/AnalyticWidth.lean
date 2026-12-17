import NativeZeroRow
import GlobalScatterQuantile
open MeasureTheory Real Set Finset Filter Metric
open scoped BigOperators ContDiff Classical Topology Matrix
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 800000
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeDensityChart CubeTensorMoments EmpiricalReservoir EmpiricalOrdinary
open EmpiricalPrice (spectralClass spectralClass_compact)
open PolynomialBandShift (Frame)
abbrev FourthFamilies (p:ℕ):=ℝ×Tensor p 4×(Slots p 3→Slots p 3→ℝ)
def pulledFamilies (p:ℕ)(flag:Bool)(s:Entries p×ℝ):FourthFamilies p:=
  (toScatter0 (levelFamily0 p flag) s,toScatter4 (levelFamily4 p flag) s,toScatter33 (levelFamily33 p flag) s)

def covLevel {p}(z:QChart p):Entries p×ℝ:=(qscatter z.1.1,z.2)
def shiftedLevel {p}(f:Entries p×ℝ→FourthFamilies p)(z:QChart p):Entries p×ℝ:=
  let s:=covLevel z;let m:=qthird z.1.2 z.1.1;let u:=f s
  (s.1,s.2+(z.1.2^2*u.1+CubeTensorMoments.lin u.2.1 (qfourth z.1.2 z.1.1)+CubeTensorMoments.bil u.2.2 m m))
theorem covlevel_smooth {p}(r:ℕ):ContDiff ℝ r (covLevel (p:=p)):=
  (chart_marks_smooth r).1.prodMk contDiff_snd

theorem shift_continuous {p}(f:Entries p×ℝ→FourthFamilies p)(fc:Continuous f):Continuous (shiftedLevel f):=by
  have st:Continuous (covLevel (p:=p)):=(covlevel_smooth 1).continuous
  have mc:Continuous (fun z:QChart p=>qthird z.1.2 z.1.1):=(chart_marks_smooth 1).2.1.continuous
  have vc:Continuous (fun z:QChart p=>qfourth z.1.2 z.1.1):=(chart_marks_smooth 1).2.2.continuous
  unfold shiftedLevel CubeTensorMoments.lin CubeTensorMoments.bil
  have cs:=fc.comp st
  apply Continuous.prodMk (continuous_fst.comp st)
  apply (continuous_snd.comp st).add
  apply Continuous.add
  · apply Continuous.add
    · exact ((continuous_snd.comp continuous_fst).pow 2).mul (continuous_fst.comp cs)
    · apply continuous_finset_sum;intro i _
      exact ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp cs))).mul ((continuous_apply i).comp vc)
  · apply continuous_finset_sum;intro i _;apply continuous_finset_sum;intro j _
    have term:= (continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp cs)))
    exact (term.mul ((continuous_apply i).comp mc)).mul ((continuous_apply j).comp mc)

theorem shifted_at_anchor {p}(f:Entries p×ℝ→FourthFamilies p)(s:Entries p×ℝ):
    covLevel (anchorChart s.1 s.2)=s ∧ shiftedLevel f (anchorChart s.1 s.2)=s:=by
  rcases s with ⟨S,a⟩
  have e:qscatter ((0,S,0,0):QuarticData p)=S:=by ext i j;simp [qscatter]
  simp [covLevel,shiftedLevel,anchorChart,e,qthird,qfourth,CubeTensorMoments.lin,CubeTensorMoments.bil]
  exact e

structure AnalyticWidth {p k}(F:Frame p k 4)(s:RankGeometry)(η:ℝ)(flag:Bool) where
  width : TrueWidth F s η flag
  q : Family0 p
  f : Entries p×ℝ→FourthFamilies p
  V : Set (Entries p×ℝ)
  O : Set (EV k×(ℝ×ℝ))
  C : ℝ
  H : ℝ
  smooth_q : ContDiff ℝ 7 q
  smooth_f : ContDiff ℝ 7 f
  open_V : IsOpen V
  class_in_V : spectralClass p s.lower s.upper η 1⊆V
  agrees_q : EqOn q (scatterRadius p) V
  agrees_f : EqOn f (pulledFamilies p flag) V
  open_O : IsOpen O
  packed_in_O : packedCoefficientClass F (spectralClass p s.lower s.upper η 1) (1+sqrt k)⊆O
  physical : EqOn width.w (fun z=>qcalibratedWidth q (fun t=>(f t).1) (fun t=>(f t).2.1) (fun t=>(f t).2.2) (packedChart F z)) O
  positive_cap : 0<C
  radius : ∀u,0<q u ∧ q u<C
  bounded : ∀x j,width.w x j≤H
  cap : 2*H≤C

theorem analytic_width_exists {p k:ℕ}[NeZero p](F:Frame p k 4)(s:RankGeometry){η:ℝ}(ep:0<η)(flag:Bool):
    Nonempty (AnalyticWidth F s η flag):=by
  cases p with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ p=>
    let K:=spectralClass (p+1) s.lower s.upper η 1
    have kc:IsCompact K:=spectralClass_compact ..
    let orig:=pulledFamilies (p+1) flag
    have sm(x)(xs:x∈K):ContDiffAt ℝ (6+1:ℕ) orig x:=by
      have sh:=true_spectral_shapes s.lower_pos s.upper_pos ep xs (6+1) flag
      exact sh.2.2.1.prodMk ((contDiffAt_pi.mpr sh.2.2.2.1).prodMk (contDiffAt_pi.mpr (fun i=>contDiffAt_pi.mpr (sh.2.2.2.2 i))))
    obtain ⟨f,Vf,L,M,Rf,d,opF,inF,eqF,regF,_⟩:=AnyBand.compact_physical_fit K kc 6 orig sm
    obtain ⟨q,Vq,c,Cq,Rq,cp,cQ,opQ,inQ,eqQ,regQ,qb,_⟩:=global_scatter_quantile (p:=p+1) (B:=1) 6 s.lower_pos s.upper_pos ep
    let V:=Vf∩Vq
    have opV:IsOpen V:=opF.inter opQ
    have inV:K⊆V:=fun _ z=>⟨inF z,inQ z⟩
    obtain ⟨χ⟩:=true_width_exists F s ep flag
    obtain ⟨B,bc⟩:=(isCompact_closedBall (0:EV k×ℝ×ℝ) χ.R).exists_bound_of_continuousOn χ.smooth.continuous.continuousOn
    let H:=max 1 B
    have hb(x)(j):χ.w x j≤H:=by
      by_cases xr:‖x‖≤χ.R
      · apply (le_abs_self _).trans;change ‖χ.w x j‖≤H
        exact (norm_le_pi_norm _ _).trans ((bc x (mem_closedBall_zero_iff.mpr xr)).trans (le_max_right ..))
      · rw [χ.outer x (lt_of_not_ge xr) j];exact le_max_left ..
    let C:=1+max (2*H) Cq
    have qC:Cq<C:=lt_of_le_of_lt (le_max_right ..) (by dsimp [C];linarith)
    have hC:2*H≤C:=(le_max_left ..).trans (by dsimp [C];linarith)
    let geom:=packedChart F
    let O:=χ.O ∩ ((covLevel ∘ geom) ⁻¹' V ∩ (shiftedLevel f ∘ geom) ⁻¹' V)
    have oo:IsOpen O:=χ.domain_open.inter ((opV.preimage ((covlevel_smooth 1).continuous.comp (packedChart_smooth F 1).continuous)).inter
      (opV.preimage ((shift_continuous f regF.continuous).comp (packedChart_smooth F 1).continuous)))
    have incl:packedCoefficientClass F K (1+sqrt k)⊆O:=by
      intro x hx;obtain ⟨t,tx,anchor⟩:=hx.2
      change anchorChart t.1 t.2=geom x at anchor
      have eq:=shifted_at_anchor f t
      refine ⟨χ.domain_contains hx,?_,?_⟩
      · change covLevel (geom x)∈V;rw [←anchor,eq.1];exact inV tx
      · change shiftedLevel f (geom x)∈V;rw [←anchor,eq.2];exact inV tx
    refine ⟨⟨χ,q,f,V,O,C,H,regQ,regF,opV,inV,fun _ z=>eqQ z.2,fun _ z=>eqF z.1,oo,incl,?_,cQ.trans qC,
      fun u=>⟨cp.trans_le (qb u).1,(qb u).2.trans qC⟩,hb,hC⟩⟩
    intro x hx;rw [χ.agrees hx.1]
    let z:=geom x
    have eqf:f (covLevel z)=orig (covLevel z):=eqF hx.2.1.1
    have eqq:q (shiftedLevel f z)=scatterRadius (p+1) (shiftedLevel f z):=eqQ hx.2.2.2
    funext j
    change sqrt (z.1.1.2.1 j j)*scatterRadius (p+1) (shiftedLevel orig z)=sqrt (z.1.1.2.1 j j)*q (shiftedLevel f z)
    rw [eqq];congr 2
    unfold shiftedLevel;dsimp only;rw [eqf]
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.analytic_width_exists
