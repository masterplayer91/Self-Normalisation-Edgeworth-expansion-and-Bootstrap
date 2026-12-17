import HD44.RLevelFaceLabels
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore sign_norm sign_on)
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {M L K H B A κ y R W g c₀ δ : ℝ}
variable {I : Finset (Fin p)} {s θ d : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι] {q : ι → ℕ}

/-- The imaginary part grows by a factor D on the annulus. The small outer
radius controls that term. The lower bound on D controls the real tilt. -/
theorem decay_mass (bn : 0 ≤ B) (ln : 0 ≤ L) (cn : 0 ≤ c₀)
    (outer : 2*B*c₀ ≤ δ) (room : 2*B*(L+1) ≤ δ*Dsize n p)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (hd : On d I) (unit : ∑ j,d j^2 = 1)
    (yn : 0 ≤ y) (hi : y ≤ c₀*√(I.card:ℝ)*(√(Dsize n p))^3)
    (a : Fin p → ι → ℝ) (ca : ∀ j, ∑ i, |a j i| ≤ B) :
    ∑ i,‖MarkLF.faceCoef n a θ d y i‖ ≤ δ*((I.card:ℝ)*Dsize n p) := by
  have dn := zero_le_one.trans (size_lb (n:=n) (p:=p))
  have yb : y ≤ c₀*Dsize n p*√(I.card:ℝ)*√(Dsize n p) := by
    refine hi.trans_eq ?_
    rw [pow_succ,Real.sq_sqrt dn]
    ring
  refine (MarkLF.face_mass a bn (mul_nonneg cn dn) ln ht tp hd unit yn yb ca).trans ?_
  have mx := mul_le_mul_of_nonneg_right outer dn
  have h : B*(L+1+c₀*Dsize n p) ≤ δ*Dsize n p := by linarith only [mx,room]
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg I.card)).trans_eq (by ring)

theorem decay_radius (bn : 0 ≤ B) (ln : 0 ≤ L) (dp : 0 < δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ 2*B*c₀ ≤ δ ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ n p : ℕ, ∀ [NeZero n] [NeZero p], goalRate n p < τ →
        2*B*(L+1) ≤ δ*Dsize n p := by
  let c₀ := δ/(2*(B+1))
  refine ⟨c₀,by unfold c₀;positivity,?_,exp (-(2*B*(L+1)/δ))^4,by positivity,?_⟩
  · unfold c₀
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2*(B+1))]
    linarith
  · intro n p _ _ rate
    have lg := Uniform.Cubic.cutoff_log rate
    have h := (Uniform.Cubic.log_dim_room (n:=n) (p:=p)).2
    rw [mul_comm δ,←div_le_iff₀ dp]
    linarith only [h,lg,show 0 ≤ 2*B*(L+1)/δ by positivity]

end HD44.Six.Counts.SparseRank.TrialPoly
