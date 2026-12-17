import SelfNormalized.Section817PopPair

/-! From paired uncentered rows to the actual centered wild CDF at a
deterministic radius. Centering costs order D³/n in the second moment. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
open OrdinaryWildThreeHalves.Move
open OrdinaryWildThreeHalves (logSize rate localGaussianSlope logSize_ge_one rate_squared)
variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
set_option maxHeartbeats 2000000

theorem before_centering_margin {ε U:ℝ} (ep:0<ε) (un:0≤U) (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P → momentBound P (4+ε) U →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → ∀ t : ℝ,
      |(∫ x, rawCDF ν t x ∂sample P n) - curve A t| ≤ C*((logSize n p)^3/n) ∧
      (∫ x, (rawCDF ν t x-curve A t)^2 ∂sample P n) ≤ 3*(C*((logSize n p)^3/n)) := by
  obtain ⟨C,S,cp,sp,H⟩ := pair_rate_margin ep un h
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P A data extra fac t
  have e := H n p P A data extra fac
  rw [curve_law]
  exact ⟨e.mean (cube_test p t),e.square (cube_test p t)⟩

theorem actual_mse_margin {ε U:ℝ} (ep:0<ε) (un:0≤U) (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P → momentBound P (4+ε) U →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → ∀ s : ℝ,
      curve A s ∈ Icc (η/2) (1-η/2) →
      (∫ x, errSq ν s (curve A s) x ∂sample P n) ≤ C * ((logSize n p)^3/n) := by
  obtain ⟨C,S,cp,sp,raw⟩ := before_centering_margin ep un h
  let e := η/2
  let H := limitFactor M B e
  let J := jointCap M K B e
  let W := windowFactor M B e
  let L := 2*localGaussianSlope K (e/2)*W
  have ep : 0 < e := half_pos h.eta_pos
  have eu : e < 1 := by unfold e; linarith [h.eta_lt]
  have kp := h.lower.trans_le h.ordered
  have wt := transfer_weight h.weights
  obtain ⟨z,wz⟩ := wt.2.2.exists
  have bp : 0 ≤ B := (abs_nonneg _).trans wz
  have hp : 0 ≤ H := by unfold H limitFactor denomSize; positivity
  have jp : 0 ≤ J := by unfold J jointCap; linarith [spike_pos h.moment K B e]
  refine ⟨18*C+3*(L^2+J)+H,S,by positivity,sp,?_⟩
  intro n p _ _ P A data extra fac s cent
  have bgt : (rate n p)^2 ≤ (logSize n p)^3/n := rate_squared.le
  have r := (sq_nonneg _).trans bgt
  by_cases small : H * (rate n p)^2 < 1
  · obtain ⟨hn,ru,sm,dm,su⟩ := threshold small bp
    have bad := joint_bound P ν A (design data) wt fac h.moment bp kp ep eu hn ru sm dm cent
    let u := windowSize n p M B e
    have un : 0 ≤ u := div_nonneg (mul_nonneg (window_pos h.moment bp e).le
      (zero_le_one.trans (logSize_ge_one n p))) (sqrt_nonneg _)
    have c : u*sqrt (logSize n p) = W*rate n p := window_eq
    have slope (t : ℝ) (near : |t-s| ≤ u) : |curve A t-curve A s| ≤ L*rate n p := by
      have q := absolute_slope P A (design data) fac kp ep eu cent un (c.trans_le su) near
      rw [c,←mul_assoc] at q
      exact q
    have bound := mse_transfer P A ν s u (L*rate n p) (C*((logSize n p)^3/n)) (J*(rate n p)^2)
      (fun t => (raw n p P A data extra fac t).2) slope un bad
    apply bound.trans
    linarith only [mul_le_mul_of_nonneg_left bgt (add_nonneg (sq_nonneg L) jp),
      mul_nonneg hp r]
  · have one := unit_bound P ν s (curve A s) n (ep.le.trans cent.1)
      (cent.2.trans (sub_le_self _ ep.le))
    apply one.trans
    linarith only [not_lt.mp small,mul_le_mul_of_nonneg_left bgt hp,
      mul_nonneg cp.le r,mul_nonneg (add_nonneg (sq_nonneg L) jp) r]


end SelfNormalized.WildCube.Replica
