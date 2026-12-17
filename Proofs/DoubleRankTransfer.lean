import FiniteCalibration
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open Experiments AuditRevision

/-- A single observed parent, including trial levels whose infimum need
not be attained. The only possible change of decision is a strip around
the bias-corrected smooth rank evaluated on those same rows. -/
theorem double_rank_strip {n p:ℕ}[NeZero n][NeZero p](s:Target)(x:Rows n p)
    {η a u v e m:ℝ}(η0:0<η)(η1:η≤1)(aa:a∈Icc η (1-η))
    (c:ℝ→ℝ)(u0:0≤u)(u1:u≤1/4)(v0:0≤v)(c0:|c a|≤u)
    (small:u+2*(v+u^2)≤η/2)
    (lip:∀b∈Icc (η/2) (1-η/2), |c b-c a|≤u*|b-a|)
    (fit:∀b∈Icc (η/2) (1-η/2),|outerCoverage empirical s x b-(b+c b)|≤v)
    (raw:|leftRank s x-m|≤e)(outside:e+2*(v+u^2) < |m+c a-a|):
    empiricalDouble s x η a ↔ m+c a<a := by
  have bounds:=abs_le.mp c0
  have dd:0≤v+u^2:=add_nonneg v0 (sq_nonneg _)
  have hi:a-c a+2*(v+u^2)∈Icc (η/2) (1-η/2):=⟨by linarith [aa.1],by linarith [aa.2]⟩
  have inv:=abs_le.mp (calibrated_rank_error empirical s x η a u v c u0 u1 v0 c0 lip fit hi)
  have rr:=abs_le.mp raw
  rw [empirical_double_order s x η0 η1]
  rcases lt_or_ge (m+c a) a with lt|ge
  · rw [abs_of_neg (by linarith: m+c a-a<0)] at outside
    exact iff_of_true (by linarith [inv.1,rr.2]) lt
  · rw [abs_of_nonneg (by linarith:0≤m+c a-a)] at outside
    exact iff_of_false (by linarith [inv.2,rr.1]) (not_lt_of_ge ge)

/-- Exact calibration propagated through a random width supplied by both
halves of the tested data. The two displayed expansion errors occur at
the same deterministic level a and have opposite leading coefficients. -/
theorem double_fitted_coverage {X Y:Type*} [MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)(ν:Measure Y)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {n p:ℕ}[NeZero n][NeZero p](s:Target)(samples:X×Y→Rows n p)
    {η a:ℝ}(η0:0<η)(η1:η≤1)(aa:a∈Icc η (1-η))
    (bad:Set (X×Y))(u v e m:X×Y→ℝ)(c:(X×Y)→ℝ→ℝ)
    (W:X→ℝ)(V:Y→ℝ)(iw:Integrable W μ)(iv:Integrable V ν)
    (good:∀z∉bad,
      0≤u z ∧ u z≤1/4 ∧ 0≤v z ∧ |c z a|≤u z ∧ u z+2*(v z+(u z)^2)≤η/2 ∧
      (∀b∈Icc (η/2) (1-η/2), |c z b-c z a|≤u z*|b-a|) ∧
      (∀b∈Icc (η/2) (1-η/2), |outerCoverage empirical s (samples z) b-(b+c z b)|≤v z) ∧
      |leftRank s (samples z)-m z|≤e z ∧ e z+2*(v z+(u z)^2)≤W z.1+V z.2)
    (K ξ d err₀ err₁:ℝ)
    (sm:MeasurableSet {z:X×Y| |m z+c z a-a|≤2*W z.1})
    (tm:MeasurableSet {z:Y×X| |m z.swap+c z.swap a-a|≤2*V z.1})
    (first:∀x,ν.real {y| |m (x,y)+c (x,y) a-a|≤2*W x}≤K*W x+ξ)
    (second:∀y,μ.real {x| |m (x,y)+c (x,y) a-a|≤2*V y}≤K*V y+ξ)
    (expansion:|(μ.prod ν).real {z|m z<a}-a-d|≤err₀)
    (response:|(μ.prod ν).real {z|m z+c z a<a}-(μ.prod ν).real {z|m z<a}+d|≤err₁):
    |(μ.prod ν).real {z|empiricalDouble s (samples z) η a}-a|≤
      (μ.prod ν).real bad+K*((∫x,W x ∂μ)+(∫y,V y ∂ν))+2*ξ+err₀+err₁ := by
  let A:={z|empiricalDouble s (samples z) η a}
  let B:={z|m z+c z a<a}
  let S:={z:X×Y| |m z+c z a-a|≤2*W z.1}
  let T:={z:Y×X| |m z.swap+c z.swap a-a|≤2*V z.1}
  have sw:∀z,z∉bad→z∉S→z.swap∉T→(z∈A↔z∈B):=by
    intro z zg zs zt
    obtain ⟨u0,u1,v0,ca,size,lip,fit,raw,wd⟩:=good z zg
    change ¬ |m z+c z a-a|≤2*W z.1 at zs
    change ¬ |m z+c z a-a|≤2*V z.2 at zt
    exact double_rank_strip s (samples z) η0 η1 aa (c z) u0 u1 v0 ca size lip fit raw
      (by linarith [lt_of_not_ge zs,lt_of_not_ge zt])
  have estimate:=fitted_width_to_coverage μ ν A B bad S T sm tm W V iw iv K ξ sw first second
  obtain ⟨f1,f2⟩:=abs_le.mp expansion
  obtain ⟨g1,g2⟩:=abs_le.mp response
  obtain ⟨e1,e2⟩:=abs_le.mp estimate
  change |(μ.prod ν).real A-a|≤_
  change _≤(μ.prod ν).real B-_+d at g1
  change (μ.prod ν).real B-_+d≤_ at g2
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.double_fitted_coverage
