import SelfNormalized.Section838Calibration
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open Base
set_option maxHeartbeats 8000000
variable {B K M κ η c L : ℝ}

open Response (Calibrated tolerance rootCost slopeCost largeCost stretch windowCost)
theorem calibrated_coverage (mn : 0 ≤ M) (kn:0<κ) (kp : 0 < K) (ep : 0 < η) (eu : η < 1/2)
    (lb : 1 ≤ L) (bt : 1 ≤ B) (cl : jointCoef M B < L) :
    ∃ c H V Z₀ : ℝ, 0<c ∧ 0 < H ∧ 0 ≤ V ∧ 0 < Z₀ ∧
    ∀ (k m p : ℕ) [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]
      (P : ProbabilityMeasure (Fin p → ℝ)) (ν : ProbabilityMeasure ℝ)
      (F : Matrix (Fin p) (Fin p) ℝ) (γ a U q δ : ℝ),
    dataClass P M κ K → boundedWeights ν B → (∫ z,z^3 ∂(ν:Measure ℝ)) = 1 →
    (∀ i j,(∑ t,F i t*F j t)=correl P i j) →
    2*η≤a → a≤1-2*η → 0≤U → 0≤q →
    0 < δ → δ ≤ singletonLimit L →
    let n := k+m
    let D := logSize n p
    let R := D^3/n
    let A := slopeCost κ K η c ^ 2
    let B₀ := largeCost κ K η c
    let L₀ := 1+Response.factor η
    let r₀ := logSize 1 p
    let r₁ := stretch κ K η c ^ 2 * r₀
    let D₁ := stretch κ K η c ^ 2 * D
    R ≤ 1 → R ≤ tolerance (rootCost M κ K η c) η →
    c*windowCost κ K η B A*√δ ≤ 1/2 →
    ∃ s f, Calibrated n P F M κ K η c a s f ∧
    ∃ (rn₁ : 0 < r₁) (size : mass (linearArray n P F s f⁻¹) ≤ √r₁),
    let l := s-1/√r₀
    let h₀ := 1+|s|
    let W := responseWeights n P F s r₀
    let W₁ := fittedWeights n P F s f⁻¹ r₁ rn₁ size
    let S := responseScale n P F s r₀
    let g := responseScale n P F s r₁*r₁/f
    let α := f⁻¹*S
    let ω := jointWeights F l L U W
    let b := bill (m:=n) R H (D^3/(n:ℝ)^2) ω
    let charge := recenterPrice K η 1 L U V (q+S*translationCost B)
    let u := fun x => 7*(charge*b x)/f
    let d := √(r₁/(n:ℝ))
    let τ := fourth ν
    let Y := scoreFn (P:Measure (Fin p → ℝ)) τ d W₁.forms.quad W₁.forms.cube W₁.forms.envelope W₁.lin
    let Z := fun x : Rows n p => maximum .upper x + g*empirical Y x
    let width := fun x => W₁.radius n D₁ M τ B₀ L₀ d Y (halves k m x).1 +
                          W₁.radius n D₁ M τ B₀ L₀ d Y (halves k m x).2
    let μ := Base.sample P n
    let cov := fun x (y : Rows n p) => ∀ j t,
      D^2*(crossTotal (centered y) j t/n-correl P j t)^2 ≤
        productsCoef B M*(colRisk D x j+colRisk D x t)
    (∀ x ∉ originalBad M D, R ≤ b x → b x < δ → cov x x →
        let h := windowCost κ K η B A * √(b x)
        let t := tCorrection P F x s f⁻¹ ν
        let u₀ := gaussianMaxCDF F s + gCorrection P F x s
        let N := fun v => f*impulse W r₀ α x v
        let test := fun y ξ z v => IntersectionEstimate ν F y ξ
          (halfWidth D (jointCoef M B) h₀ h f (b x) x)
          (feeCol (D^3/(n:ℝ)^2) (b x) x) (lastIndex (rate n p)) l z L U v (q*b x)
        Scale γ a f u₀ t (charge*b x) h ∧
        (∀ j : ℝ, |j| ≤ h → test x (fun _ => 0) (s+j/f) (u₀+j)) ∧
        (∀ v ∉ refitOut x D B, cov x (draw x v) → |N v| ≤ h/2 →
          ∀ j : ℝ, |j| ≤ h →
            test (draw x v) (fun _ => 0) (s+j/f)
              (gaussianMaxCDF F s+gCorrection P F (draw x v) s+j)) ∧
        (∀ j : ℝ, |j| ≤ h → test x (fun v => N v/f) (s+j/f) (u₀+j+t))) →
    |μ.real {x | wildDouble ν .upper x γ a} - a| ≤
      ((6*M+M)*(r₁^2/n) + (Z₀+(1+(paddedCost K η 1 L U+6)*colConst H 0 M)/δ)*R +
        μ.real (closeBand Z (fun x => width x + u x) s)) +
      |μ.real {x | Z x ≤ s} - a| := by
  obtain ⟨c,cp,cal⟩:=Response.gaussian_calibration mn kn kp ep eu
  obtain ⟨H,V,Z₀,hp,vn,zp,cov⟩:=coverage_reduction (κ:=κ) mn kp ep (by linarith)
    zero_le_one lb bt cl
  refine ⟨c,H,V,Z₀,cp,hp,vn,zp,?_⟩
  intro k m p _ _ _ _ P ν F γ a U q δ law wt match3 fac lo hi un qn dp ds
    n D R A B₀ L₀ r₀ r₁ D₁ one sm short
  obtain ⟨s,f,w⟩:=cal n p P F a law fac lo hi sm
  obtain ⟨fp,rp,rd,rp₁,rd₁,do₁,sl,sz,_,_,aa,gb⟩:=w.normalizations
  refine ⟨s,f,w,rp₁,sz,?_⟩
  intro l h₀ W W₁ S g α ω b charge u d τ Y Z width μ covar tests
  have pos:=Response.norm_positive kn K η
  have ap:0<A:=pow_pos (mul_pos cp pos) _
  have bn:0≤B₀:=mul_nonneg (mul_pos cp pos).le (zero_le_one.trans (Response.radius_one kn cp.le))
  have ln:0≤L₀:=add_nonneg zero_le_one (zero_le_one.trans (Response.fac_one _))
  have ls:l≤s:=sub_le_self _ (by positivity)
  have eq:s-l=1/√r₀:=sub_sub_cancel _ _
  have ans:=cov k m p P ν F γ a s f l r₀ r₁ D₁ U h₀ q A B₀ L₀ δ law wt match3 fac
    w.cen.lower w.cen.upper eq.le ls un qn (by unfold h₀;positivity) fp ap bn ln dp ds
    one do₁ sl w.level rp rd rp₁ rd₁ sz aa gb
  apply ans
  intro x hx rb bd co
  have wn:0≤windowCost κ K η B A:=by
    unfold windowCost
    have:=Response.upper_pos κ K η
    positivity
  have nn:0≤b x:=le_trans (div_nonneg (pow_nonneg (zero_le_one.trans (logSize_ge_one n p)) _) (Nat.cast_nonneg _)) rb
  have few: c*windowCost κ K η B A*√(b x) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt bd.le) (mul_nonneg cp.le wn)).trans short
  obtain ⟨hn,_,_,s1,s2,s3,_⟩:=w.margins B ap.le nn few
  exact ⟨_,hn,s1,s2,s3,tests x hx rb bd co⟩
#print axioms calibrated_coverage
end OrdinaryWildThreeHalves.Calibration.Endpoints
