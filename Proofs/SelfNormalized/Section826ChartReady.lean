import SelfNormalized.Section826BoxSimultaneous
import SelfNormalized.Section826ChartWidth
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

def ChartReady (η D H:ℝ) (R:Entries p) (χ:ScatterSpace p→ℝ):Prop:=
  ∀{n:ℕ} [NeZero n], 1/(n:ℝ)^2≤η/(16*(p:ℝ)) →
  ∀(x:Rows n p), ‖scatterEntry (normalizedRows x)-R‖≤D →
  ∀b∈Icc η (1-η), ∀w:NumSpace p→ℂ,Continuous w → (∀s,‖w s‖≤1) →
    (∀t,χ t∈Icc (0:ℝ) 1) ∧
    (∀t,(∀j l,|t (quadraticSlot j l)|<D) → χ t=1 ∧ chartWidth x b t=exactWidth x b t) ∧
    SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (inset n (chartWidth x b))) ∧
    SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (outset n (chartWidth x b)))

theorem Correlation.ready (cor:Correlation R κ U) (kp:0<κ) (up:0<U) (ep:0<η):
    ∃(D H:ℝ)(χ:ScatterSpace p→ℝ), 0<D ∧ 0≤H ∧ ChartReady η D H R χ:=by
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  let D:=min (1/8:ℝ) (κ/(288*p))
  have dp:0<D:=lt_min (by norm_num) (by positivity)
  have ds:4*D≤1/2:=by linarith [show D≤1/8 from min_le_left ..]
  have small:36*(p:ℝ)*(4*D)≤κ/2:=by
    have l: D≤κ/(288*p):=min_le_right ..
    linarith [(le_div_iff₀ (by positivity:0<288*(p:ℝ))).mp l]
  obtain ⟨χ,F,fo,clip,all⟩:=cor.width_control kp up dp ds small ep (scatterOrder p)
  refine ⟨D,volume.real (Metric.closedBall (0:ScatterSpace p) (2*D)) *
      movingCost p (scatterOrder p) F,χ,dp,
      mul_nonneg measureReal_nonneg (movingCost_nn _ _ fo),?_⟩
  intro n inst le x near b hb w wc wb
  obtain ⟨hit,ok⟩:=all x near b hb
  have np:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have t:0≤1/(n:ℝ)^2:=by positivity
  have e:1/(n:ℝ)^2≤1:=by rw [div_le_iff₀ (by positivity:0<(n:ℝ)^2)];nlinarith
  have lo:=ok (-(1/(n:ℝ)^2)) (by rwa [abs_neg,abs_of_nonneg t]) (by rwa [abs_neg,abs_of_nonneg t])
  have hi:=ok (1/(n:ℝ)^2) (by rwa [abs_of_nonneg t]) (by rwa [abs_of_nonneg t])
  refine ⟨clip,hit,?_,hi.smoothBand wc wb 4 n⟩
  unfold inset
  simp only [sub_eq_add_neg]
  exact lo.smoothBand wc wb 4 n

#print axioms Correlation.ready

end SelfNormalized.TwoRunBounds
end
