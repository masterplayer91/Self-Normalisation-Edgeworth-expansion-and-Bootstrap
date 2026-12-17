import HD44.FittedInversion
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Uniform.Cubic (On dir_l1_general outside outside_meas band band_meas prefactor
  pre_meas pre_norm scaleB heightB far_norm gau_integral blur_lower width_cutoff smoothing)
open Counts.SparseRank (order blurWidth blockExponent)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {L G N T J κ c₀ q : ℝ} {I : Finset (Fin p)}
variable {s x θ : Vec p}

/-- Choose the smoothing constant before the band bound. Its upper threshold
uses the product J*T. The small-rate cutoff is independent of n and p. -/
theorem far_scale (T κ L N G : ℝ) :
    ∃ J : ℝ, 1 ≤ J ∧ 4*(L+N+(G+1)+(2*√Real.pi+2)) ≤ J ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ q, Location n p q T →
    let σ := scaleB n p I.card J q
    let h := heightB n p I.card J
    let b := blockExponent n p I.card T κ
    J*T ≤ Dsize n p ∧ 0 < σ ∧ σ ≤ 1 ∧ 0 < h ∧ σ*h = blurWidth n p I.card q ∧
      b + log (8*I.card) ≤ h^2/2 := by
  let J := max (2*(|Counts.massCost T κ+5|+9)) (4*(L+N+(G+1)+(2*√Real.pi+2)))
  have ja : 2*(|Counts.massCost T κ+5|+9) ≤ J := le_max_left ..
  have jp : 1 ≤ J := by linarith [abs_nonneg (Counts.massCost T κ+5)]
  obtain ⟨τ,tp,width⟩ := width_cutoff T
  refine ⟨J,jp,le_max_right ..,min τ (exp (-(J*T))^4),lt_min tp (by positivity),?_⟩
  intro n p hn hp rate I ine io q loc
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp rate
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
  have ud : logInv n p ≤ Dsize n p := by linarith only
    [(Uniform.Cubic.log_dim_room (n:=n) (p:=p)).2, size_lb (n:=n) (p:=p)]
  exact ⟨(Uniform.Cubic.cutoff_log r₂).le.trans ud,
    smoothing loc ku ja (width n p r₁ q loc I.card io)⟩

end HD44.Six.Osc.Retain
