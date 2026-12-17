import SelfNormalized.Section839TailGeneral
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open WildCountSupport.Specification (correl)
variable {k m n p : ℕ}
variable {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K η s g C H c d a b r R t : ℝ}
set_option maxHeartbeats 2100000

open Base
open OrdinaryWildThreeHalves.EvenFit.Moving (weight)
variable {ι : Type*} [Fintype ι] {τ ρ u Λ f charge L₀ Q X T V β B₀ : ℝ}
variable {ω:Fin p→ℝ}
set_option maxHeartbeats 4400000

def calibratedBandCost (M κ K η c B L U H Q u ρ : ℝ) :=
  rawCost M K η B (Response.largeCost κ K η c) (1+Response.factor η)
    (paddedCost K η 1 L U+6) H (Response.stretch κ K η c ^2) (21*c*Q) u ρ

theorem calibrated_charge [NeZero p]
    (w : Response.Calibrated n P F M κ K η c a s f) (ch : 0≤charge) (cc : charge≤Q) :
    densityScale p*(7*charge/f) ≤ 21*c*Q := by
  have lower : √(logSize 1 p) ≤ f*c := (div_le_iff₀ w.cp).mp w.lower
  have df:=(densityScale_bound (n:=1) (p:=p) le_rfl).trans
    (mul_le_mul_of_nonneg_left lower (by norm_num))
  have hi:=div_nonneg (mul_nonneg (by norm_num: (0:ℝ)≤7) ch) w.fp.le
  apply (mul_le_mul_of_nonneg_right df hi).trans
  have eq:3*(f*c)*(7*charge/f) = 21*c*charge:=by
    have fp:=w.fp
    field_simp
    <;>ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left cc (mul_nonneg (by norm_num) w.cp.le)

variable [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]

/-- The actual two fitted radii and the calibration surcharge of the
coverage reduction, simultaneously at all dimensions in the small-rate
regime. The constant is independent of n, p and the calibration level. -/
theorem calibrated_band
    (w : Response.Calibrated (k+m) P F M κ K η c a s f)
    (mn:0≤M) (kp:0<κ) (up:0<K) (ep:0<η) (eu:η<1) (ln:0≤L) (un:0≤U)
    (hn:0≤H) (ct:|τ|≤B^4) (ch:0≤charge) (cc:charge≤Q)
    (gap:projectedGap P 1 u ρ) (gu:0<u) (gr:0≤ρ) (ru:ρ<1)
    (bal₁:k+m≤3*k) (bal₂:k+m≤3*m) (small:logSize (k+m) p^3/(k+m:ℕ)≤1) :
    let n:=k+m
    let D:=logSize n p
    let R:=D^3/n
    let B₀:=Response.largeCost κ K η c
    let L₀:=1+Response.factor η
    let r₀:=logSize 1 p
    let r₁:=Response.stretch κ K η c ^2*r₀
    let D₁:=Response.stretch κ K η c ^2*D
    ∀ (rn₁:0<r₁) (size:mass (linearArray n P F s f⁻¹) ≤ √r₁),
    let l:=s-1/√r₀
    let W:=responseWeights n P F s r₀
    let W₁:=fittedWeights n P F s f⁻¹ r₁ rn₁ size
    let g:=responseScale n P F s r₁*r₁/f
    let ω:=jointWeights F l L U W
    let b:=bill (m:=n) R H (D^3/(n:ℝ)^2) ω
    let extra:=fun x=>7*(charge*b x)/f
    let d:=√(r₁/(n:ℝ))
    let Y:=scoreFn (P:Measure (Vec p)) τ d W₁.forms.quad W₁.forms.cube W₁.forms.envelope W₁.lin
    let Z:=fun x:Rows n p=>maximum .upper x + g*empirical Y x
    let width:=fun x=>W₁.radius n D₁ M τ B₀ L₀ d Y (halves k m x).1 +
                       W₁.radius n D₁ M τ B₀ L₀ d Y (halves k m x).2
    let μ:=Base.sample P n
    μ.real (closeBand Z (fun x=>width x + extra x) s) ≤ calibratedBandCost M κ K η c B L U H Q u ρ * R:=by
  intro n D R B₀ L₀ r₀ r₁ D₁ rn₁ size l W W₁ g ω b extra d Y Z width μ
  have fp:=w.fp
  obtain ⟨_,_,_,_,rd₁,_,sl,_,_,_,_,gb⟩:=w.normalizations
  have st : 1≤Response.stretch κ K η c:=Response.radius_one kp w.cp.le
  have bn:0≤B₀:=mul_nonneg (mul_pos w.cp (Response.norm_positive kp K η)).le
    (zero_le_one.trans st)
  have lo:1≤L₀:=le_add_of_nonneg_right (zero_le_one.trans (Response.fac_one _))
  have dn:0≤D:=zero_le_one.trans (logSize_ge_one _ _)
  have dd:D≤D₁:=le_mul_of_one_le_left dn (one_le_pow₀ st)
  have gn:0≤g:=div_nonneg (mul_nonneg (responseScale_pos ..).le rn₁.le) fp.le
  have dsmall:d^2 ≤ D₁/n:=by
    unfold d
    rw [sq_sqrt (by positivity)]
    exact div_le_div_of_nonneg_right rd₁ (Nat.cast_nonneg _)
  have ls:l≤s:=sub_le_self _ (by positivity)
  have eq:s-l=1/√r₀:=sub_sub_cancel _ _
  have jw:=joint_weights W w.cen.law w.cen.fac up ep eu zero_le_one w.cen.lower w.cen.upper
    eq.le ls ln un
  have nn(j):0≤ω j:=(show (0:ℝ)≤1/p by positivity).trans (jw.1 j)
  have cn:0≤7*charge/f:=by positivity
  exact raw_band (τ:=τ) (d:=d) (g:=g) (ω:=ω) (f:=f) (charge:=charge)
    (Λ:=Response.stretch κ K η c ^2) W₁ w.cen mn bn lo bal₁ bal₂ hn cn nn jw.2.2.2
    gn gb sl (calibrated_charge w ch cc) dd le_rfl dsmall ct gap gu gr ru small

#print axioms calibrated_band
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
