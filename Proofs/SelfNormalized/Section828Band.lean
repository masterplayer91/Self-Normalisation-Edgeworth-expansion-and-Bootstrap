import SelfNormalized.Section828Moving
import SelfNormalized.Section827TubeInterval

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1800000
variable {n p m : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

/-- Both endpoints of the strip move on the original rows. The open left
edge is below the closed band by a strictly positive amount. -/
def gapCharge (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p)
    (f:Rows n p→ℝ) (T r:ℝ) (x:Rows n p):ℝ:=
  movingGap w χ d₀ f r x+2*T/(n:ℝ)^2

variable {f:Rows n p→ℝ}

theorem moving_indicator (cor:Correlation (correl P) κ U) (kp:0<κ) (up:0<U)
    (dp:0<D) (ds:4*D≤1/2) (sm:36*(p:ℝ)*(4*D)≤κ/2)
    (ep:0<η) (ready:ChartReady (η/2) D H (correl P) χ)
    (q:KernelLaw n T w K) (tn:0≤T) (le:1/(n:ℝ)^2≤(η/2)/(16*(p:ℝ)))
    (cut:∀v,2*D<‖v‖ → χ v=0) (hd:d₀∉badScatter P n D)
    (fc:∀x, f x ∈ Icc (3*η/4) (1-3*η/4))
    (rp:0<r) (ru:r≤η/8) (x:Rows n p):
    ({y|y∈stableScatter P n D ∧ |rawRank y-f y|≤r}:Set _).indicator
      (fun _=>(1:ℝ)) x ≤ gapCharge w χ d₀ f T r x:=by
  obtain ⟨al,ah⟩:=fc x
  have lo:f x-2*r∈Icc (η/2) (1-η/2):=by constructor <;> linarith
  have hi:f x+r∈Icc (η/2) (1-η/2):=by constructor <;> linarith
  refine le_trans ?_ (tube_faces cor kp up dp ds sm (half_pos ep) ready q tn le cut hd lo hi
    (by linarith) x)
  by_cases h:x∈{y|y∈stableScatter P n D ∧ |rawRank y-f y|≤r}
  · obtain ⟨hl,hu⟩:=abs_le.mp h.2
    have e:x∈{y:Rows n p|y∉badScatter P n D ∧ f x-2*r<rawRank y ∧ rawRank y≤f x+r}:=
      ⟨h.1,by linarith,by linarith⟩
    rw [indicator_of_mem h,indicator_of_mem e]
  rw [indicator_of_not_mem h]
  exact indicator_nonneg (fun _ _=>zero_le_one) x

theorem moving_shell (hm:momentBound P 6 M)
    (cor:Correlation (correl P) κ U) (kp:0<κ) (up:0<U)
    (dp:0<D) (ds:4*D≤1/2) (sm:36*(p:ℝ)*(4*D)≤κ/2)
    (ep:0<η) (ready:ChartReady (η/2) D H (correl P) χ)
    (q:KernelLaw n T w K) (tn:0≤T) (le:1/(n:ℝ)^2≤(η/2)/(16*(p:ℝ)))
    (cut:∀v,2*D<‖v‖ → χ v=0) (hd:d₀∉badScatter P n D)
    (fm:Measurable f) (fc:∀x, f x ∈ Icc (3*η/4) (1-3*η/4))
    (bn:0≤b) (jn:1≤J) (mj:1+p*M≤J) (large:1+p*M≤J*(η/8))
    (rs:1/(n:ℝ)^2≤η/8)
    (small:let e:=gapCharge w χ d₀ f T (1/(n:ℝ)^2)
           Integrable e (sample P n) ∧ (∫x,e x ∂sample P n)≤J*(1/(n:ℝ)^2))
    (wide:∀r:ℝ,1/(n:ℝ)^2≤r → r≤η/8 →
       let e:=fun x=>sixthWidth x*gapCharge w χ d₀ f T r x
       Integrable e (sample P n) ∧ (∫x,e x ∂sample P n)≤J*(1/(n:ℝ)^2)*r):
    (sample P n).real {x|x∈stableScatter P n D ∧ |rawRank x-f x|≤b*sixthWidth x}≤
      8*(1+b)*J*(1+log (n:ℝ))*(1/(n:ℝ)^2):=by
  let Z:=fun x=>|rawRank x-f x|
  have zm:Measurable Z:=(raw_rank_measurable.sub fm).abs
  have bp{r:ℝ}:=moving_indicator (r:=r) cor kp up dp ds sm ep ready q tn le cut hd fc
  have g(r:ℝ):MeasurableSet {x|x∈stableScatter P n D ∧ Z x≤r}:=
    (protected_meas P n D).inter (measurableSet_le zm measurable_const)
  obtain ⟨wi,wm⟩:=sixthWidth_mean (n:=n) P M hm
  have wn(x:Rows n p):0≤sixthWidth x:=(sixthWidth_pos x).le
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have rp:0<1/(n:ℝ)^2:=by positivity
  refine shell_bound jn bn sixthWidth_measurable wi wn zm (fun x=>abs_nonneg _) ?_ ?_ ?_
  · rw [←integral_indicator_one (g _)]
    exact (integral_mono ((integrable_const _).indicator (g _)) small.1 (bp rp rs)).trans small.2
  · intro r hr _
    rcases le_total r (η/8) with u|u
    · have bnd:=wide r hr u
      rw [←integral_indicator (g r)]
      refine (integral_mono (wi.indicator (g r)) bnd.1 ?_).trans bnd.2
      intro x
      have t:=mul_le_mul_of_nonneg_left (bp (rp.trans_le hr) u x) (wn x)
      by_cases h:x∈{y|y∈stableScatter P n D ∧ |rawRank y-f y|≤r}
      · simpa only [Z,indicator_of_mem h,mul_one] using t
      simpa only [Z,indicator_of_not_mem h,mul_zero] using t
    have h:1+p*M≤J*r:=large.trans (mul_le_mul_of_nonneg_left u (by linarith))
    refine (setIntegral_le_integral wi (ae_of_all _ wn)).trans (wm.trans ?_)
    exact (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)
  exact wm.trans ((div_le_div_of_nonneg_right mj (sq_nonneg _)).trans_eq (by ring))

#print axioms moving_shell

end SelfNormalized.TwoRunBounds.Pop
end
