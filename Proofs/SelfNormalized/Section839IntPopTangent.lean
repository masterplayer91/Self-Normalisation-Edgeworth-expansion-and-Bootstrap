import SelfNormalized.Section839IntPopPattern
import SelfNormalized.Section839IntPopFlipAll
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open EvenFit (outer)
open EvenFit.One (gramResponse)
open OrdinaryWildThreeHalves.AdaptiveSieve
set_option maxHeartbeats 3200000
variable {n p : ℕ} {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ K l g s β f η c τ B a : ℝ}


namespace Response
variable {k m:ℕ} [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]
variable {ν:ProbabilityMeasure ℝ} {z b r u ρ:ℝ}

def tangentCost (M κ K η c B z b r u ρ:ℝ) :=
  localCost M κ K η c B z b (Strip.restorePrice M K η 1 (retainedEnergy M κ K η c B) r +
    Strip.flipTotal M (retainedEnergy M κ K η c B) K η r u ρ)

/-- The common shift and nonlinear denominators are restored at the
    maximum level. The only local input concerns intersections of
    retained linear tangent scores. -/
theorem Calibrated.population_tangent (w:Calibrated (k+m) P F M κ K η c a s f)
    (mn:0≤M) (wt:boundedWeights ν B)
    (l₀:0<stretch κ K η c ^ 2 * logSize 1 p)
    (size:mass (linearArray (k+m) P F s f⁻¹) ≤ √(stretch κ K η c ^ 2 * logSize 1 p))
    (small:logSize (k+m) p^3/((k+m:ℕ):ℝ) ≤ 1) (zn:0≤z) (bn:0≤b)
    (rp:0<r) (bal₁:k+m≤3*k) (bal₂:k+m≤3*m)
    (gap:Strip.projectedGap P 1 u ρ) (up:0<u) (r0:0≤ρ) (r1:ρ<1) :
    let n:=k+m
    let D:=logSize n p
    let R:=D^3/n
    let m' :=lastIndex (rate n p)
    let l:=stretch κ K η c ^ 2 * logSize 1 p
    let W:=fittedWeights n P F s f⁻¹ l l₀ size
    let g:=responseScale n P F s l*l/f
    let Y:=Strip.rowScore P W (fourth ν) (√(l/(n:ℝ)))
    let Z:=fun x:Rows n p=>maximum .upper x+g*empirical Y x
    let μ:=Base.sample P n
    let G:=movedCorrection n P F s g Y
    let e:=fun J=>b*R*cover (padded F s) z J
    let X:=Strip.tangentRetained (n:=n) (Strip.scaled n g Y) r s
    (∀J:Finset (Fin p), J.Nonempty → J.card≤m' →
      |μ.real {x|J⊆X x} - (upperIntersection F J s + G J)| ≤ e J) →
    |μ.real {x|Z x≤s}-a| ≤ tangentCost M κ K η c B z b r u ρ*R := by
  intro n D R m' l W g Y Z μ G e X localEstimate
  obtain ⟨fp,_,_,_,_,_,_,_,_,_,_,gb⟩:=w.normalizations
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have rt:=zero_lt_one.trans_le (radius_one (η:=η) (U:=K) w.cen.kp w.cp.le)
  have sp:=responseScale_pos n P F s l
  have lp:0<l:=l₀
  have gn:0≤g:=by unfold g;positivity
  have cap:g≤largeCost κ K η c*stretch κ K η c*√D:=by
    refine le_trans gb ?_
    rw [sqrt_mul (sq_nonneg _),sqrt_sq rt.le,mul_assoc]
  have en:0≤Calibration.energy M (fourth ν):=by unfold Calibration.energy;positivity
  have eo:0≤retainedEnergy M κ K η c B:=by unfold retainedEnergy Calibration.energy;positivity
  have sc:HasScore (P:Measure (Vec p)) Y (Calibration.energy M (fourth ν)):=
    Strip.actual_score w.cen.law mn W (fourth ν) _
  let H:=Strip.scaled n g Y
  have hs:HasScore (P:Measure (Vec p)) H (retainedEnergy M κ K η c B):=by
    have hh:=sc.scale (g/√D)
    have gg: g/√D≤largeCost κ K η c*stretch κ K η c:=(div_le_iff₀ (sqrt_pos.mpr dp)).mpr cap
    have ub:=pow_le_pow_left₀ (div_nonneg gn (sqrt_nonneg _)) gg 2
    exact ⟨hh.meas,hh.int,hh.zero,hh.second,hh.est.trans
      (mul_le_mul ub (actual_energy_price mn wt) en (sq_nonneg _))⟩
  have xm:∀J,MeasurableSet (X ⁻¹' {J}):=Strip.tangentRetained_meas hs.meas _ _
  have shift (x:Rows n p):√D*empirical H x=g*empirical Y x:=by
    change √D*((∑i,H (x i))/n)=_
    rw [←mul_div_assoc]
    exact Strip.full_shift Y g x
  have same:(fun x:Rows n p=>maximum .upper x+√D*empirical H x)=Z:=
    funext fun x=>congrArg (maximum .upper x+·) (shift x)
  have rest := Strip.retained_restore w.cen mn small rp hs eo
    (show |√D|≤1*√D by rw [abs_of_nonneg (sqrt_nonneg _),one_mul])
  let X₀:=Strip.retained (n:=n) H (√D) r s
  change |μ.real {x| (fun u:Rows n p=>maximum .upper u+√D*empirical H u) x≤s}-
    μ.real {x|X₀ x=∅}| ≤ Strip.restorePrice M K η 1 (retainedEnergy M κ K η c B) r*R at rest
  rw [same] at rest
  have flip:= Strip.flips_all w.cen mn small rp hs eo bal₁ bal₂ gap up r0 r1
  have diff:= (Strip.pattern_diff μ H s r).trans flip
  have total: |μ.real {x|Z x≤s}-μ.real {x|X x=∅}| ≤
      (Strip.restorePrice M K η 1 (retainedEnergy M κ K η c B) r +
       Strip.flipTotal M (retainedEnergy M κ K η c B) K η r u ρ)*R:=by
    rw [add_mul]
    exact (abs_sub_le _ (μ.real {x|X₀ x=∅}) _).trans (add_le_add rest diff)
  exact w.population_local mn wt l₀ size small zn bn X xm total localEstimate

#print axioms Calibrated.population_tangent
end Response
end OrdinaryWildThreeHalves.Calibration.Endpoints
