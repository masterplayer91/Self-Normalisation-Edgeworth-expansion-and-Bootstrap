import SelfNormalized.Section829MarkIntegral
import SelfNormalized.Section829MarkBuild
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
open SelfNormalized.CubeDensityChart
variable {x y d₀:Rows n p} {D K J A W:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}


/-- The marked term may be replaced, to sixth-width accuracy, by a uniformly
Lipschitz function of the non-linear slots only. All constants are uniform over
the choice of (admissible) anchor, rank level, and sample size. -/
theorem moment_profile [NeZero p]
    (cor:Correlation (correl P) κ U) (kp:0<κ)
    (dp:0<D) (ds:4*D≤1/2) (sm:36*(p:ℝ)*(4*D)≤κ/2) (hn:0≤H) (ep:0<η):
    ∃C:ℝ,0<C ∧ ∀ n:ℕ,∀[NeZero n],
    ∀(w:NumSpace p→ℂ)(χ:ScatterSpace p→ℝ)(d₀:Rows n p)(a:ℝ),
    d₀∉badScatter P n D → (∀v,2*D<‖v‖→χ v=0) →
    SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)) →
    ∃f:Rows n p→ℝ,(∀x,|f x|≤η/8) ∧ (∀x,|f x|≤C*√(sixthWidth x)) ∧
    (∀x,|f x-globalMark w χ d₀ a x|≤C*sixthWidth x) ∧
    ∀x y,|f x-f y|≤C*‖nonlin x-nonlin y‖:=by
  have cp:0<κ/4:=by positivity
  obtain ⟨V,vp,wt⟩:=spectral_of_smoothBand p cp hn 4 (scatterOrder p)
  let m:=4*firstOrder p (scatterOrder p)
  let W:=weightedCost (κ/4) m V
  let A:=2*leadCost ((p:ℝ)*2)*W
  let B:=A*√(1+(p:ℝ)*8)
  let L:=(1+5*coeffCost p)*W
  let K:=128*W
  have wp:0<W:=by
    have e:=expCost_pos cp m
    unfold W weightedCost
    positivity
  have ap:0<A:=by
    have e:=leadCost_pos (by positivity:0≤(p:ℝ)*2)
    unfold A;positivity
  have bp:0<B:=by unfold B;positivity
  have lp:0<L:=by
    have e:=coeffCost_pos p
    unfold L;positivity
  have np:0<K:=by unfold K;positivity
  let C:=A+(2/(η/8)*A^2+K)+(L+B/D)
  have ca:A≤C:=by
    unfold C
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have ce:2/(η/8)*A^2+K≤C:=by
    unfold C
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left ap.le) (by positivity)
  have cl:L+B/D≤C:=by unfold C;exact le_add_of_nonneg_left (by positivity)
  refine ⟨C,ap.trans_le ca,?_⟩
  intro n _ w χ d₀ a hd cut hf
  let g:=anchored w χ d₀ a
  have wg:spectralWeight volume (κ/4) m n V g:=by
    simp only [g,anchored,jetBand,add_zero]
    exact translation (center d₀) (wt n _ hf)
  have safe(x:Rows n p)(hx:‖shift d₀ x‖≤3*D):MarkSafe κ x:=
    MarkSafe.of_shift cor kp dp ds sm hd hx
  have size(x:Rows n p)(hx:‖shift d₀ x‖≤3*D):|rawMark g x|≤A*√(sixthWidth x):=
    ((safe x hx).raw_size cp vp.le wg).2
  have bound(x:Rows n p)(hx:‖shift d₀ x‖≤3*D):|rawMark g x|≤B:=
    (size x hx).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (safe x hx).width) ap.le)
  have near(x:Rows n p)(hx:‖shift d₀ x‖≤3*D):
      |rawMark g x-globalMark w χ d₀ a x|≤K*sixthWidth x:=
    (safe x hx).raw_near cp vp.le wg
  have dist(x y:Rows n p)(hx:‖shift d₀ x‖≤3*D)(hy:‖shift d₀ y‖≤3*D):
      |rawMark g x-rawMark g y|≤L*‖nonlin x-nonlin y‖:=
    (safe x hx).raw_lip cp vp.le wg (safe y hy)
  obtain ⟨f,ft,fa,fe,fl⟩:=build_local dp (by positivity:0<η/8) ap.le bp.le lp.le np.le
    dist bound size near (fun _ h=>globalMark_vanish hn cut hf h)
  exact ⟨f,ft,fun x=>(fa x).trans (mul_le_mul_of_nonneg_right ca (sqrt_nonneg _)),
    fun x=>(fe x).trans (mul_le_mul_of_nonneg_right ce (sixthWidth_pos x).le),
    fun x y=>(fl x y).trans (mul_le_mul_of_nonneg_right cl (norm_nonneg _))⟩

#print axioms moment_profile
end SelfNormalized.TwoRunBounds.Pop
end
