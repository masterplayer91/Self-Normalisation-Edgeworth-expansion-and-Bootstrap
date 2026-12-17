import SelfNormalized.Section838StripBad
import SelfNormalized.Section838StripSquare
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 770000
open Set
variable [NeZero n] [NeZero p]

/-- Exponential price for all small-denominator exceptions. -/
theorem denominator (law : dataClass P M κ U) (ss : 1 < s) :
    (Base.sample P n).real (small_denominator n p s) ≤
      (p:ℝ)*exp (-(n:ℝ)*(1/s^2)^2/(4*(1+M))) := by
  let E := fun j : Fin p => {x : Rows n p | coordinateEmpiricalSquare j x ≤ 1-1/s^2}
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have sp := zero_lt_one.trans ss
  have h1 : 1/s^2 < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ ss (by decide : 2 ≠ 0))
  have q : 0 ≤ 1-1/s^2 := sub_nonneg.mpr h1.le
  have lq : (1-1/s^2)^2 ≤ 1-1/s^2 :=
    by rw [sq];exact mul_le_of_le_one_left q (sub_le_self _ (by positivity))
  have sub : small_denominator n p s ⊆ ⋃ j,E j := by
    rintro x ⟨j,hj⟩
    refine Set.mem_iUnion.mpr ⟨j,?_⟩
    have h := pow_le_pow_left₀ (show 0 ≤ columnNorm x j from sqrt_nonneg _) hj.le 2
    unfold columnNorm at h
    rw [sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_pow,sq_sqrt np.le] at h
    exact (div_le_iff₀' np).mpr (h.trans (mul_le_mul_of_nonneg_left lq np.le))
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  have e := fun j : Fin p => lower_empirical_square (n:=n) P law j
    (show 0 ≤ 1/s^2 by positivity)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) (fun j _ => e j))

#print axioms denominator
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
