import NestedUpperPrograms
import QuarticCoverageReduction
open MeasureTheory Real Set Filter
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalReservoir EmpiricalEndpoint EmpiricalRankEvents
open PolynomialBandShift (Frame)

/-- Remove the local small-price condition and eventual restriction uniformly
over sample sizes, for a fixed deterministic upper population moment bound. -/
theorem unguarded_double_parent {p q:ℕ}[NeZero p](F:Frame p q 3)
    {κ K η b ρ D M:ℝ}(ep:0<η)(mp:0≤M)(bp:0<b)
    (model:parentProgram F κ K η b ρ D true):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),standardRows P → momentBound P 4 M → spectralBounds P κ K →
    liftGap P 3 b ρ → (∀ᵐx ∂(P:Measure (Vec p)),‖x‖≤D*sqrt n) →
    ∀a∈Icc η (1-η),|coverage P (rule (n:=n) .calibratedUpper η) a-a|≤C/(n:ℝ):=by
  obtain ⟨A,C,δ,_,cp,dp,eventually⟩:=model
  obtain ⟨N,g⟩:=eventually_atTop.mp eventually
  let L:=1+(p:ℝ)*M
  have lp:0<L:=by dsimp [L];positivity
  let B:ℝ:=1+(N:ℝ)+C*L+L/δ
  refine ⟨B,by dsimp [B];positivity,?_⟩
  intro n _ P std mom spec gap cap a ac
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  haveI:IsProbabilityMeasure (Measure.pi fun _:Fin n=>(P:Measure (Vec p))):=Measure.pi.instIsProbabilityMeasure _
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have crude:|coverage P (rule (n:=n) .calibratedUpper η) a-a|≤1:=by
    have l:0≤coverage P (rule (n:=n) .calibratedUpper η) a:=measureReal_nonneg
    have r:coverage P (rule (n:=n) .calibratedUpper η) a≤1:=measureReal_le_one
    exact abs_le.mpr ⟨by linarith only [l,ep,ac.2],by linarith only [r,ep,ac.1]⟩
  have bdN:(N:ℝ)≤B:=by exact (show (N:ℝ)≤1+N by linarith).trans ((le_add_of_nonneg_right (mul_nonneg cp.le lp.le)).trans (le_add_of_nonneg_right (div_nonneg lp.le dp.le)))
  have bdδ:L/δ≤B:=by exact le_add_of_nonneg_left (show 0≤1+(N:ℝ)+C*L by positivity)
  have bdC:C*L≤B:=by exact (le_add_of_nonneg_left (show 0≤1+(N:ℝ) by positivity)).trans (le_add_of_nonneg_right (div_nonneg lp.le dp.le))
  by_cases large:N≤n
  · by_cases price:parentPrice p n M≤δ
    · have lb:localBand F P b (A*EmpiricalCube.maxFreq n p) ρ:=fun t ht=>EmpiricalTube.liftGap_frame F P bp.le gap t ht.1
      have e:=g n large P mp std mom spec lb cap price a ac
      simp only [levelCenter,if_true,add_zero] at e
      change |coverage P (rule (n:=n) .calibratedUpper η) a-a|≤C*(L/n) at e
      exact e.trans ((by rw [←mul_div_assoc];exact div_le_div_of_nonneg_right bdC np.le))
    · have nb:(n:ℝ)≤L/δ:=by
        apply (le_div_iff₀ dp).mpr
        have dz:δ<L/(n:ℝ):=lt_of_not_ge price
        simpa [mul_comm] using ((lt_div_iff₀ np).mp dz).le
      exact crude.trans ((one_le_div np).mpr (nb.trans bdδ))
  · have nb:(n:ℝ)≤N:=by exact_mod_cast (lt_of_not_ge large).le
    exact crude.trans ((one_le_div np).mpr (nb.trans bdN))

/-- The two local analytic estimates imply the printed class-uniform
coverage assertion for every positive sample size. The parent in both
nested bootstrap steps is obtained by actual finite empirical resampling. -/
theorem double_rate_from_two_programs (p:ℕ)[NeZero p]{η M κ K b ρ:ℝ}
    (ep:0<η)(eu:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1)
    (raw:∀q:ℕ,∀F:Frame p q 3,∀k L a c r:ℝ,0<k → 0<L → 0<a → a≤1/2 → 0<c → 0≤r → r<1  →  rawUpperProgram F k L a c r)
    (fit:∀q:ℕ,∀F:Frame p q 3,∀k L a c r D J:ℝ,0<k → 0<L → 0<a → a≤1/2 → 0<c → 0≤r → r<1 → 0<D → 0≤J → ∀flag,
      fittedProgramKernel F k L a c r D J flag):
    FixedEmpiricalRate p (fun _ _ x a=>empiricalDouble .upper x η a) 4 1 η M κ K b ρ 3:=by
  cases p with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ p=>
    apply quartic_coverage_from_bounded (p+1) 3 .calibratedUpper ep eu mp kp Kp bp r1
    intro D U k L c r dp up kp lp cp r0 rr
    obtain ⟨q,⟨F⟩⟩:=PolynomialBandShift.frame_exists (p+1) 3
    exact unguarded_double_parent F ep up cp (nested_parent_program p q F ep eu kp lp cp r0 rr dp (raw q F) (fit q F))
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.double_rate_from_two_programs
