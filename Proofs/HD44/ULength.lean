import HD44.ULengthCore
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Uniform.Cubic (On cutoff_log log_dim_room small_order)
open Counts.SparseRank (order)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p]
  {c C L M A B G t u : ℝ}

/-- A common rate cutoff suffices for every admissible block, tilt and
frequency. The frozen-row reserve is chosen before the frequency and
length constants, as required for choosing the shell. -/
theorem length_cutoffs (bn : 1 ≤ B) (ln : 0 ≤ L) (ap : 1 ≤ A) (gn : 0 ≤ G) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ {M c C : ℝ}, 0 ≤ M → 0 < c → 2 ≤ C →
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ k : ℕ, 1 ≤ (k:ℝ) → k ≤ order n p →
    ∀ t : ℝ, c*√(k:ℝ)*(√(Dsize n p))^3 ≤ |t| →
      let h := length n p k C t
      let u := (k:ℝ)*Dsize n p/(4*B)
      0 < h ∧ moveCost n p k h ≤ 1 ∧
      0 ≤ u ∧ u ≤ Dsize n p^2 ∧ u*B ≤ logInv n p * Dsize n p ∧
      exp ((A+1)*Dsize n p + h*mgfBill n p u L B-u*S) ≤ exp (-G*((k:ℝ)*Dsize n p)) ∧
      (k:ℝ) ≤ Dsize n p ∧ L*eps n p ≤ 1/64 ∧ eps n p ≤ 1 ∧
      (∀ (I : Finset (Fin p)) (θ : Vec p), I.card=k → On θ I →
        (∑ j,θ j^2 ≤ L*((k:ℝ)*Dsize n p)) → ∀ x,|score n θ x| ≤ logInv n p) := by
  refine ⟨lengthReserve G A B L,lengthReserve_nn bn ln ap gn,?_⟩
  intro M c C mn cp cn
  let Z := max 2 (max ((C/c^2)^2) (4*L))
  obtain ⟨τ,tp,num⟩ := Uniform.Cubic.one_cutoff mn zero_lt_one (le_refl (0:ℝ)) cp C Z
  refine ⟨min τ (exp (-(2+64*L))^4),lt_min tp (by positivity),?_⟩
  intro n p hn hp rate k kp ko t lo
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp rate
  obtain ⟨_,kx,cut,z,size,_⟩ := num n p r₁ k kp ko
  obtain ⟨du,zc,dx⟩ := (by simpa only [Z,max_le_iff] using z :
    2 ≤ Dsize n p ∧ (C/c^2)^2 ≤ Dsize n p ∧ 4*L ≤ Dsize n p)
  obtain ⟨mp,au⟩ := length_motion cp cn kp kx du cut zc size lo
  have large := cutoff_log r₂
  have lg : 2 ≤ logInv n p := by linarith only [large,ln]
  obtain ⟨_,kl,_,eu⟩ := small_order lg ko
  obtain ⟨un,us,uc⟩ := length_parameter bn kl kx rfl
  refine ⟨mp,au,un,us,uc,length_mgf bn ln ap kp au rfl,kx,?_,eu,?_⟩
  · have ep := eps_pos (n:=n) (p:=p)
    have b : 64*L ≤ exp (logInv n p) :=
      le_trans (by linarith only [large]) (add_one_le_exp _)
    rw [logInv,exp_neg,exp_log ep] at b
    have e := mul_le_mul_of_nonneg_right b ep.le
    rw [inv_mul_cancel₀ ep.ne'] at e
    linarith only [e]
  · intro I θ eq ht tilt
    subst k
    exact score_bound ht tilt ln dx lg kl

end HD44.Six.Osc.Retain
