import SelfNormalized.Section822Bound
import SelfNormalized.Section822Radius
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

variable {a:Fin k→ℂ} {s V H T c B:ℝ}

def factor (P:ProbabilityMeasure (Vec p)) (n:ℕ) (a:Fin k→ℂ) (s D:ℝ) (J:Fin k→Fin p)
    (h:Vec p→ℝ) (H T:ℝ) (z:Vec p→ℂ) :=
  mean P (fw (guard J h H T) z (shift n a s D J h))

/-- Both estimates use the original law, even for a subprobability transform.
The error for a killed row is accounted for by B, once at either sign. -/
theorem row [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (w:Scale a s D V) (J:Fin k→Fin p) (hn:0≤H) (tn:0≤T) (bn:0≤B)
    (bh:1≤B*H^4) (bt:1≤B*T^2)
    (hc:cap (guard J h H T) (Z n a J) (shift n a s D J h) c)
    (hr:cap (guard J h H T) (-Z n a J) (shift n a s D J h) c) :
    let F:=factor P n a s D J h H T
    let z:=Z n a J
    ‖even (F z) (F (-z)) - (1+popQuadraticForm P J a/(2*n))‖ ≤
       fee c (2*V/√n) B 4 * Motion.price k L M ∧
    ‖odd (F z) (F (-z))‖ ≤ fee c (2*V/√n) B 3 * Motion.price k L M := by
  intro F z
  let d:=shift n a s D J h
  let E:=guard J h H T
  let f:=fw E z d
  let g:=fw E (-z) d
  have em:=guard_meas J sc.meas H T
  have zm:Measurable z:=by unfold z Z linearWave rawBlockRow;fun_prop
  have dm:Measurable d:=by
    have hm:=sc.meas
    unfold d shift common Dq quadraticWave rawBlockRow;fun_prop
  have fi:Integrable f (P:Measure (Vec p)):=fw_int hc em zm dm
  have gi:Integrable g (P:Measure (Vec p)):=fw_int hr em zm.neg dm
  have cr:=wallet_charge sc data J
  have vn:=w.nonneg
  have vn':0≤2*V/√n:=by positivity
  have t(x:Vec p)(i:ℕ)(q:mass J h x^i≤64*wallet J h x) :
      radius (z x) (d x)^i≤64*(2*V/√n)^i*wallet J h x := by
    refine (pow_le_pow_left₀ (rnon _ _) (scaled_radius w n J h x) i).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left q (pow_nonneg vn' i)).trans_eq (by ring)
  have pnt:=bound hc hr bn cr.nn (guard_price J hn tn bn bh bt)
    (fun x=>t x 4 (mass_bound J h x)) (fun x=>t x 3 (mass_bound3 J h x))
  let q:=fun x=>1+core (z x) (d x)
  have r:=norm_price cr (fun x=>even (f x) (g x)-q x) (fee_nn c vn' bn 4) (fun x=>(pnt x).1)
  have t':=norm_price cr (fun x=>odd (f x) (g x)-z x) (fee_nn c vn' bn 3) (fun x=>(pnt x).2)
  obtain ⟨zi,ze⟩:=Z_mean data n a J
  obtain ⟨qi,qe⟩:=center (n:=n) data sc a s D J
  have i1:Integrable (fun x=>(f x+g x)/2) (P:Measure (Vec p)):=(fi.add gi).div_const _
  have i2:Integrable (fun x=>(f x-g x)/2) (P:Measure (Vec p)):=(fi.sub gi).div_const _
  unfold even at r
  unfold odd at t'
  erw [integral_sub i1 qi,integral_div,integral_add fi gi,qe] at r
  erw [integral_sub i2 zi,integral_div,integral_sub fi gi,ze,sub_zero] at t'
  exact ⟨r,t'⟩

end OrdinaryWildThreeHalves.EvenFit.Signed
