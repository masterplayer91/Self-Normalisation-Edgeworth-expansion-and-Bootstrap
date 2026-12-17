import SelfNormalized.Section817BoxUniform
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open SelfNormalized.Specification (projectedGap)
open Section813
variable {k p n m:ℕ} {P:ProbabilityMeasure (Vec p)}
variable {M κ U L b ρ W s d:ℝ}

theorem uniform_score_box [NeZero k]
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (wo:1≤W) (ln:0≤L) (mn:0≤M) (l u:Vec k):
    ∃C:ℝ,0<C ∧ ∀ (n p m:ℕ) [NeZero n] [NeZero p]
      (P:ProbabilityMeasure (Vec p)),dataClass P M κ U → projectedGap P m b ρ →
      ∀(J:Fin k ↪ Fin p), k≤m → ∀(h:Vec p→ℝ) (s:ℝ),
      Score P h L → |s|≤W*√(logSize n p) →
      |rawBox n P J s (motion h) l u -
        rawBox n P J s (fun _=>0) l u| ≤ C*(logSize n p^3/n):=by
  let A:=max (gate k b ρ L) (boxConstant k W L M b ρ l u)
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro n p m _ _ P data cr J km h s bd sh
  have pos:0≤logSize n p^3/n:=by have:=logSize_ge_one n p;have:=zero_lt_one.trans_le this;positivity
  by_cases fine:gate k b ρ L * (logSize n p^3/n)≤1
  · obtain ⟨nn,fit,bulk,sm⟩:=gate_implies bp rn ru ln fine
    exact ((moved_rectangle nn data cr bd J km bp rn ru fit bulk wo ln mn sh l u
      (width_positive ln ru)).trans (billing bp rn ru wo ln mn bulk sm l u)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) pos)
  refine le_trans (b:=1) ?_ ((le_of_not_ge fine).trans
    (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) pos))
  unfold rawBox
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

end OrdinaryWildThreeHalves.EvenFit.Motion
