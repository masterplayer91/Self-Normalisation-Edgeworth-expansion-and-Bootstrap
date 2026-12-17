import SelfNormalized.Section839IntPopBonf
import SelfNormalized.Section839IntPopSum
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
variable [NeZero n] [NeZero p] {ν:ProbabilityMeasure ℝ} {q z b T:ℝ}
def populationCost (M κ K η c B z b T:ℝ):=
  T+3*genBudget K η 0 2 + 2*b*(genBudget K η 0 z+exp (1+z)) + covCost M κ K η c B

/-- Reduction for the exact moved maximum in calibrated_coverage. X is any
retained exceedance pattern, not necessarily independent over coordinates.
Restoration and the short-block signed Fourier comparisons remain explicit
hypotheses. The signed correction is summed through lastIndex. -/
theorem Calibrated.population_patterns (w:Calibrated n P F M κ K η c a s f)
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
    (∀J:Finset (Fin p), J.card≤m →
      |μ.real {x|J⊆X x} - (upperIntersection F J s + G J)| ≤ e J) →
    (∀J:Finset (Fin p), J.card=m →
      μ.real {x|J⊆X x} ≤ 2*upperIntersection F J s + e J) →
    |μ.real {x|Z x≤s}-a| ≤ populationCost M κ K η c B z b T*R := by
  intro D R m l W g Y Z μ G e restore err last
  have dn:1≤D:=logSize_ge_one ..
  have dp:=zero_lt_one.trans_le dn
  have rp:0≤R:=by unfold R; positivity
  have cn:=covCost_nn (B:=B) (η:=η) (c:=c) (K:=K) mn w.cen.kp
  have cen : |gaussianMaxCDF F s + partialSum G univ m - a| ≤ covCost M κ K η c B*R := by
    have yp:=Strip.actual_score w.cen.law mn W (fourth ν) (√(l/(n:ℝ)))
    have center:=moved_sum (n:=n) (F:=F) (s:=s) (g:=g) w.cen.law yp small
    change gaussianMaxCDF F s + partialSum G univ m = movedLevel n P F s g Y at center
    rw [center]
    exact (w.moved_anchor mn wt l₀ size).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ dn (by decide:2≤3)) (Nat.cast_nonneg _)) cn)
  obtain ⟨mp,sm⟩:=order_rate small
  have H := moved_bonferroni (patterns μ X) G (fun _=>measureReal_nonneg) mp zn
    (mul_nonneg bn rp) sm cen (by
      intro J j; rw [patterns_joint μ X xm]; exact err J j) (by
      intro J j; rw [patterns_joint μ X xm]; exact last J j)
  rw [patterns_avoid μ X xm] at H
  simp only [univ_inter,Finset.card_eq_zero] at H
  have gen (u:ℝ) (un:0≤u):generating (gaussianAtoms F s) u ≤ genBudget K η 0 u :=
    lower_count w.cen.law w.cen.fac w.cen.up w.cen.ep w.cen.eu (le_refl 0)
      w.cen.lower w.cen.upper (by rw [sub_self,zero_div]) le_rfl un
  have g1:=mul_le_mul_of_nonneg_left (gen 2 (by norm_num)) (show 0≤3*R by positivity)
  have g2:=mul_le_mul_of_nonneg_left (padded_budget zn (gen z zn)) (show 0≤2*(b*R) by positivity)
  refine (abs_sub_le _ (μ.real {x|X x=∅}) a).trans ((add_le_add restore H).trans ?_)
  exact (add_le_add le_rfl (add_le_add (add_le_add g1 g2) le_rfl)).trans_eq
    (by unfold populationCost; ring)

#print axioms Calibrated.population_patterns
end Response
end OrdinaryWildThreeHalves.Calibration.Endpoints
