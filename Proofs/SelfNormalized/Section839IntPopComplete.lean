import SelfNormalized.Section839IntPopBound
import SelfNormalized.Section839IntPopLast
import SelfNormalized.Section839IntPopCost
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
variable [NeZero n] [NeZero p] {ν:ProbabilityMeasure ℝ} {z b T:ℝ}
def localCost (M κ K η c B z b T:ℝ):=
  populationCost M κ K η c B (2*max z weight) (b+populationPrice M κ K η c B) T

theorem Calibrated.population_coefficient (w:Calibrated n P F M κ K η c a s f)
    (mn:0≤M) (wt:boundedWeights ν B)
    (l₀:0<stretch κ K η c ^ 2 * logSize 1 p)
    (size:mass (linearArray n P F s f⁻¹) ≤ √(stretch κ K η c ^ 2 * logSize 1 p))
    (small:logSize n p^3/n ≤ 1) :
    let D:=logSize n p
    let l:=stretch κ K η c ^ 2 * logSize 1 p
    let W:=fittedWeights n P F s f⁻¹ l l₀ size
    let g:=responseScale n P F s l*l/f
    let Y:=Strip.rowScore P W (fourth ν) (√(l/(n:ℝ)))
    ∀ J, |movedCorrection n P F s g Y J| ≤
      populationPrice M κ K η c B * cover (padded F s) weight J := by
  intro D l W g Y J
  obtain ⟨fp,_,_,_,_,_,_,_,_,_,_,gb⟩:=w.normalizations
  have kp:=w.cen.kp
  have rt:=zero_lt_one.trans_le (radius_one (η:=η) (U:=K) kp w.cp.le)
  have sn:=norm_positive kp K η
  have bn:0≤largeCost κ K η c:=by
    have cc:=w.cp
    unfold largeCost slopeCost;positivity
  have sp:=responseScale_pos n P F s l
  have lp:0<l:=l₀
  have gn:0≤g:=by unfold g; positivity
  have cap:|g|≤largeCost κ K η c*stretch κ K η c*√D:=by
    rw [abs_of_nonneg gn]
    refine le_trans gb ?_
    rw [sqrt_mul (sq_nonneg _),sqrt_sq rt.le,mul_assoc]
  have en:0≤Calibration.energy M (fourth ν):=by unfold Calibration.energy;positivity
  have eo:0≤Calibration.energy M (B^4):=by unfold Calibration.energy;positivity
  have sc:HasScore (P:Measure (Vec p)) Y (Calibration.energy M (fourth ν)):=
    Strip.actual_score w.cen.law mn W (fourth ν) _
  exact (w.cen.correction_estimate n mn sc en J).trans
    (mul_le_mul_of_nonneg_right (bounded_polyPrice mn kp (mul_nonneg bn rt.le) eo small
      cap en (actual_energy_price mn wt)) (cover_nn (padded_nn _ _) wpos _))

theorem movedCorrection_empty (Y:Vec p→ℝ) :
    movedCorrection n P F s g Y ∅ = 0:=by
  have lg(v:Vec p):linLayer P F s ∅ v=0:=by
    unfold linLayer leg
    simp
  simp [movedCorrection,movedTerm,rowTerm,lg]

/-- Only the local estimate for nonempty retained intersections and the
probability effect of restoration are needed. The last layer has no
additional assumption and the coefficient is fully population-centered. -/
theorem Calibrated.population_local (w:Calibrated n P F M κ K η c a s f)
    (mn:0≤M) (wt:boundedWeights ν B)
    (l₀:0<stretch κ K η c ^ 2 * logSize 1 p)
    (size:mass (linearArray n P F s f⁻¹) ≤ √(stretch κ K η c ^ 2 * logSize 1 p))
    (small:logSize n p^3/n ≤ 1) (zn:0≤z) (bn:0≤b)
    (X:Rows n p→Finset (Fin p)) (xm:∀J,MeasurableSet (X ⁻¹' {J})) :
    let D:=logSize n p
    let R:=D^3/n
    let m:=lastIndex (rate n p)
    let l:=stretch κ K η c ^ 2 * logSize 1 p
    let W:=fittedWeights n P F s f⁻¹ l l₀ size
    let g:=responseScale n P F s l*l/f
    let Y:=Strip.rowScore P W (fourth ν) (√(l/(n:ℝ)))
    let Z:=fun x:Rows n p=>maximum .upper x+g*empirical Y x
    let μ:=Base.sample P n
    let G:=movedCorrection n P F s g Y
    let e:=fun J=>b*R*cover (padded F s) z J
    |μ.real {x|Z x≤s}-μ.real {x|X x=∅}|≤T*R →
    (∀J:Finset (Fin p), J.Nonempty → J.card≤m →
      |μ.real {x|J⊆X x} - (upperIntersection F J s + G J)| ≤ e J) →
    |μ.real {x|Z x≤s}-a| ≤ localCost M κ K η c B z b T*R := by
  intro D R m l W g Y Z μ G e restore localEstimate
  have corr:=w.population_coefficient mn wt l₀ size small
  have an:=populationPrice_nn (B:=B) (η:=η) (K:=K) mn w.cen.kp w.cp
  have zp:0≤2*max z weight:=mul_nonneg (by norm_num) (zn.trans (le_max_left ..))
  have rn:0≤R:=by
    have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
    unfold R D; positivity
  have all(J:Finset (Fin p))(hj:J.card≤m):
      |μ.real {x|J⊆X x} - (upperIntersection F J s+G J)|≤b*R*cover (padded F s) z J:=by
    rcases eq_empty_or_nonempty J with rfl|j
    · have zero:G ∅=0:=movedCorrection_empty Y
      have null:{x|∅⊆X x}=Set.univ:=by ext; simp
      rw [null,measureReal_univ_eq_one,zero_joint,zero,add_zero,sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg bn rn) (cover_nn (padded_nn _ _) zn _)
    exact localEstimate J j hj
  have both:=terminal_absorb (X:=fun J=>μ.real {x|J⊆X x}) (F:=F) (s:=s) (G:=G)
    zn bn an (order_rate small).2 all corr
  exact w.population_patterns mn wt l₀ size small zp (add_nonneg bn an) X xm restore both.1 both.2

#print axioms Calibrated.population_local
end Response
end OrdinaryWildThreeHalves.Calibration.Endpoints
