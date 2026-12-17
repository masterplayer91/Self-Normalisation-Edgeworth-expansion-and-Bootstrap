import SelfNormalized.Section827JoinSupport
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import SelfNormalized.Section827LipBoth
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.CubeDensityChart
open SelfNormalized.EmpiricalGaussian (spectrum normalize_matrix standardized)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
open scoped Topology ContDiff
variable {R S:Entries p} {κ U η D b ε:ℝ}

variable [NeZero p] {x:Rows n p} {C L:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}




/- Strengthened chart construction following Section826ChartWidth and
Section827JoinSupport. The dependence on the fitted empirical moments
requires the actual Lipschitz constant of the common scatter cutoff. -/
def CutLip (χ:ScatterSpace p→ℝ):Prop:=
  ∃A:ℝ,0≤A ∧ ∀s t,|χ s-χ t|≤A*‖s-t‖

theorem Correlation.width_control_lip (cor:Correlation R κ U) (kp:0<κ) (up:0<U)
    (dp:0<D) (ds:4*D≤1/2) (small:36*(p:ℝ)*(4*D)≤κ/2)
    (ep:0<η) (m:ℕ):
    ∃(χ:ScatterSpace p→ℝ) (F:ℝ), 1≤F ∧ CutLip χ ∧ (∀t,χ t∈Icc (0:ℝ) 1) ∧
    ∀{n:ℕ} (x:Rows n p), ‖scatterEntry (normalizedRows x)-R‖≤D →
    ∀b∈Icc η (1-η),
      (∀t,(∀j l,|t (quadraticSlot j l)|<D) → χ t=1 ∧ chartWidth x b t=exactWidth x b t) ∧
      ∀s:ℝ, |s|≤1 → |s|≤η/(16*(p:ℝ)) →
      WidthControl m F (Metric.closedBall 0 (2*D)) (Metric.ball 0 (3*D))
        (fun t i=>chartWidth x b t i+s) χ:=by
  obtain ⟨χ,clip,one,zero,supp,q⟩:=exists_scatter_cutoff p dp
  obtain ⟨sm,B,b1,cut⟩:=q m
  obtain ⟨Z,zn,jet⟩:=cor.jet kp up (by positivity) ds small ep m
  refine ⟨χ,max B (Z+1),b1.trans (le_max_left ..),?_,clip,?_⟩
  · obtain ⟨A,l⟩:=ContDiff.lipschitzWith_of_hasCompactSupport supp (q 1).1 (by simp)
    exact ⟨A,A.property,fun s t=>by simpa only [dist_eq_norm,Real.norm_eq_abs] using l.dist_le_mul s t⟩
  intro n x near b hb
  have h:=fun {t:ScatterSpace p} (ht:‖t‖≤3*D) i j=>
    cor.local_width kp up dp ds small ep hb near ht i j
  constructor
  · intro t e
    have lt:=(quadraticSlot_lt_iff_norm t dp).mp e
    exact ⟨one t lt.le,funext fun i=>(h (by linarith:‖t‖≤3*D) i m).2.2.2.1⟩
  intro s hs hsmall
  have sz:∀t∈Metric.closedBall (0:ScatterSpace p) (2*D),‖t‖≤3*D:=by
    intro t ht;rw [Metric.mem_closedBall,dist_zero_right] at ht;linarith
  refine ⟨b1.trans (le_max_left ..),isCompact_closedBall _ _,Metric.isOpen_ball,
    Metric.closedBall_subset_ball (by linarith),?_,?_,sm.contDiffOn,?_,?_,?_⟩
  · intro t ht
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at ht
    exact zero t ht.le
  · intro t ht i
    have l:=(h (sz t ht) i m).2.2.2.2
    linarith only [l,hsmall,neg_le_abs s]
  · intro i t ht
    rw [Metric.mem_ball,dist_zero_right] at ht
    exact ((h ht.le i m).2.2.1.add (contDiffAt_const (c:=s))).contDiffWithinAt
  · intro t _ l le
    exact (cut t l le).trans (le_max_left ..)
  intro t ht i l le
  obtain ⟨mem,q₁,q₂,_⟩:=h (sz t ht) i l
  have lin:=affine_derivative_bound (slotMap p) (slot_norm p)
    (scatterEntry (normalizedRows x),b) t q₁
  refine (translate_derivative_bound q₂ hs).trans (le_trans ?_ (le_max_right B (Z+1)))
  exact add_le_add (lin.trans (jet _ mem _ l le)) le_rfl

theorem Correlation.ready_support_lip (cor:Correlation R κ U) (kp:0<κ) (up:0<U)
    (ep:0<η) (eu:η≤1/2) (ap:0<a):
    ∃(D H V:ℝ)(χ:ScatterSpace p→ℝ),0<D ∧ 0≤H ∧ 0<V ∧ 4*D≤1/2 ∧ 36*(p:ℝ)*(4*D)≤κ/2 ∧ ChartReady η D H R χ ∧ CutLip χ ∧
      ∀{n:ℕ} [NeZero n], ∀x:Rows n p,‖scatterEntry (normalizedRows x)-R‖≤D →
      ∀w:NumSpace p→ℂ,Continuous w → (∀s,‖w s‖≤1) → (∀v,2*D<‖v‖→χ v=0) ∧ JetLip w χ η a V x ∧
        ∀t∈Icc η (1-η), SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth x t)):=by
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  let D:=min (1/8:ℝ) (κ/(288*p))
  have dp:0<D:=lt_min (by norm_num) (by positivity)
  have ds:4*D≤1/2:=by linarith [show D≤1/8 from min_le_left ..]
  have small:36*(p:ℝ)*(4*D)≤κ/2:=by
    have l: D≤κ/(288*p):=min_le_right ..
    linarith [(le_div_iff₀ (by positivity:0<288*(p:ℝ))).mp l]
  obtain ⟨χ,F,fo,cl,clip,all⟩:=cor.width_control_lip kp up dp ds small ep (scatterOrder p+1)

  let K:=Metric.closedBall (0:ScatterSpace p) (2*D)
  let H:=volume.real K * movingCost p (scatterOrder p) F
  have hn:0≤H:=mul_nonneg measureReal_nonneg (movingCost_nn _ _ fo)
  obtain ⟨Z,zn,jets⟩:=cor.joint_profile kp up dp ds small ep eu fo (scatterOrder p+1)
  obtain ⟨V,vp,wt⟩:=spectral_jet_both p ap zn hn (isCompact_closedBall (0:ScatterSpace p) (2*D))
  refine ⟨D,H,V,χ,dp,hn,vp,ds,small,?_,cl,?_⟩
  · intro n inst le x near b hb w wc wb
    obtain ⟨hit,ok⟩:=all x near b hb
    have np:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
    have t:0≤1/(n:ℝ)^2:=by positivity
    have e:1/(n:ℝ)^2≤1:=by rw [div_le_iff₀ (by positivity:0<(n:ℝ)^2)];nlinarith
    have lo:=ok (-(1/(n:ℝ)^2)) (by rwa [abs_neg,abs_of_nonneg t]) (by rwa [abs_neg,abs_of_nonneg t])
    have hi:=ok (1/(n:ℝ)^2) (by rwa [abs_of_nonneg t]) (by rwa [abs_of_nonneg t])
    refine ⟨clip,hit,?_,hi.lower.smoothBand wc wb 4 n⟩
    unfold inset
    simp only [sub_eq_add_neg]
    exact lo.lower.smoothBand wc wb 4 n
  intro n inst x near w wc wb
  constructor
  · intro v hv
    have h:=(all x near η ⟨le_rfl,by linarith⟩).2 0 (by simp)
      (by rw [abs_zero];positivity)
    exact h.zero v (by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hv)
  have cv:Convex ℝ (jetArea p η):=(convex_Icc _ _).prod (convex_Icc _ _)
  have control (v:ℝ×ℝ) (hv:v∈jetArea p η):=
    (all x near v.1 hv.1).2 v.2 (jetArea_abs ep eu hv) (abs_le.mpr hv.2)
  have eq (v:ℝ×ℝ) (hv:v∈jetArea p η):
      jointProfile w χ x v = movingProfile (fun t i=>chartWidth x v.1 t i+v.2) χ w:=
    ((control v hv).factor w).symm
  have l:=wt n (jointProfile w χ x) _ cv (by
    intro v hv
    rw [eq v hv]
    exact ⟨((control v hv).continuous wc).measurable,fun z hz=>by
      simp [movingProfile,(control v hv).zero z.2 hz]⟩)
    (fun s t ht v hv=>jets x near w wb s t ht v hv χ (control v hv))
    (by intro v hv;rw [eq v hv];exact (control v hv).lower.smoothBand wc wb 4 n)
  refine ⟨?_,?_⟩
  rotate_left
  · intro t ht
    have u:=((all x near t ht).2 0 (by simp) (by rw [abs_zero];positivity)).lower.smoothBand wc wb 4 n
    simpa only [add_zero] using u
  constructor
  · intro v hv
    have u:=l.1 v hv
    rw [eq v hv] at u
    exact u
  · intro v hv y hy
    have u:=l.2 v hv y hy
    rw [eq v hv,eq y hy] at u
    exact u

#print axioms Correlation.ready_support_lip

end SelfNormalized.TwoRunBounds
end
