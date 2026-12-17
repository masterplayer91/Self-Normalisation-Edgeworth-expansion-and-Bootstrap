import SelfNormalized.Section827WideJoint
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



theorem Correlation.ready_support (cor:Correlation R κ U) (kp:0<κ) (up:0<U)
    (ep:0<η) (eu:η≤1/2) (ap:0<a):
    ∃(D H V:ℝ)(χ:ScatterSpace p→ℝ),0<D ∧ 0≤H ∧ 0<V ∧ 4*D≤1/2 ∧ 36*(p:ℝ)*(4*D)≤κ/2 ∧ ChartReady η D H R χ ∧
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
  obtain ⟨χ,F,fo,clip,all⟩:=cor.width_control kp up dp ds small ep (scatterOrder p+1)

  let K:=Metric.closedBall (0:ScatterSpace p) (2*D)
  let H:=volume.real K * movingCost p (scatterOrder p) F
  have hn:0≤H:=mul_nonneg measureReal_nonneg (movingCost_nn _ _ fo)
  obtain ⟨Z,zn,jets⟩:=cor.joint_profile kp up dp ds small ep eu fo (scatterOrder p+1)
  obtain ⟨V,vp,wt⟩:=spectral_jet_both p ap zn hn (isCompact_closedBall (0:ScatterSpace p) (2*D))
  refine ⟨D,H,V,χ,dp,hn,vp,ds,small,?_,?_⟩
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

#print axioms Correlation.ready_support

end SelfNormalized.TwoRunBounds
end
