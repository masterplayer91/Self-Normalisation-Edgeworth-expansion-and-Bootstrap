import SelfNormalized.Section828Envelope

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

/-- Fourier estimates at moving levels. These hypotheses concern integrals
of the smooth boxes. No conditional quantile or coverage occurs here. -/
structure MovingProfiles (P:RowLaw p) (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (d₀:Rows n p) (η T M a b J:ℝ) (f:Rows n p→ℝ):Prop where
  meas : Measurable f
  central : ∀x, f x ∈ Icc (3*η/4) (1-3*η/4)
  mark : ∀x, |globalMark w χ d₀ a x-(a-f x)|≤b*sixthWidth x
  base : 1≤J
  cost : 1+p*M≤J
  wideCost : 1+p*M≤J*(η/8)
  small : let e:=gapCharge w χ d₀ f T (1/(n:ℝ)^2)
          Integrable e (sample P n) ∧ (∫x,e x ∂sample P n)≤J*(1/(n:ℝ)^2)
  wide : ∀r:ℝ,1/(n:ℝ)^2≤r → r≤η/8 →
       let e:=fun x=>sixthWidth x*gapCharge w χ d₀ f T r x
       Integrable e (sample P n) ∧ (∫x,e x ∂sample P n)≤J*(1/(n:ℝ)^2)*r
  low : let l:=profileCost w χ d₀ a (inside w χ d₀ f)
        Integrable l (sample P n) ∧ -(J/(n:ℝ)^2)≤∫x,l x ∂sample P n
  high : let h:=profileCost w χ d₀ a (outside w χ d₀ f)
         Integrable h (sample P n) ∧ (∫x,h x ∂sample P n)≤J/(n:ℝ)^2

theorem profile_transfer {R:ℝ} {f:Rows n p→ℝ} {S:Set (Rows n p)}
    (hm:momentBound P 6 M) (cor:Correlation (correl P) κ U) (kp:0<κ) (up:0<U)
    (dp:0<D) (ds:4*D≤1/2) (sm:36*(p:ℝ)*(4*D)≤κ/2)
    (ep:0<η) (ready:ChartReady (η/2) D H (correl P) χ)
    (q:KernelLaw n T w K) (tn:0≤T) (le:1/(n:ℝ)^2≤(η/2)/(16*(p:ℝ)))
    (cut:∀v,2*D<‖v‖ → χ v=0) (hd:d₀∉badScatter P n D)
    (bn:0≤b) (fnn:0≤F) (rs:1/(n:ℝ)^2≤η/8) (ha:a∈Icc η (1-η))
    (bad:(sample P n).real (badScatter P n D)≤L/(n:ℝ)^2)
    (m:CloseModel P n η A F L (globalMark w χ d₀) S)
    (ci:Integrable (compensated w χ d₀ a) (sample P n))
    (re:|coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a-a-
          (∫x,compensated w χ d₀ a x ∂sample P n)|≤R/(n:ℝ)^2)
    (h:MovingProfiles P w χ d₀ η T M a b J f):
    |coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a-a|≤
      (R+3*L+T+J+8*(1+(F+b))*J*(1+log (n:ℝ)))/(n:ℝ)^2:=by
  have shell:=moving_shell hm cor kp up dp ds sm ep ready q tn le cut hd h.meas h.central
    (add_nonneg fnn bn) h.base h.cost h.wideCost rs h.small h.wide
  have d:=signed_bracket (J:=J/(n:ℝ)^2) P (ep.trans_le ha.1) (show a<1 by linarith [ha.2])
    dp ep ready q tn le hd h.meas h.central ci h.low h.high
  have g:=level_error (a:=a) (b:=F+b) (f:=f) (S:=S) (D:=D) P (by
    intro x hx
    rw [add_mul]
    exact (abs_sub_le _ (globalMark w χ d₀ a x) _).trans
      (add_le_add (m.near x hx a ha) (h.mark x)))
  have bg:=g.trans (add_le_add (add_le_add m.prob bad) shell)
  rw [abs_le] at re bg d ⊢
  rw [add_div,add_div,add_div,add_div, mul_div_assoc (3:ℝ)]
  rw [←mul_div_assoc, mul_one] at bg
  constructor <;>linarith only [re.1,re.2,bg.1,bg.2,d.1,d.2,bad]

#print axioms profile_transfer

end SelfNormalized.TwoRunBounds.Pop
end
