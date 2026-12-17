import HD44.UTiltTail
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}


open Counts.SparseRank (order)
open Uniform.Cubic (cutoff_log log_dim_room small_order scale_sq)


theorem tilt_taylor {a ℓ : ℝ} (h : 2*|a| ≤ ℓ) :
    exp (2*a) ≤ 1 + 2*a + 4*a^2 + 16*(exp ℓ * a^4) := by
  by_cases g : |2*a| ≤ 1
  · linarith only [exp_small g,show 0 ≤ exp ℓ*a^4 by positivity]
  · have t : 2*a ≤ ℓ := by linarith [le_abs_self a]
    have v := one_le_pow₀ (le_of_not_ge g) (n:=4)
    rw [show 4=2*2 by decide,pow_mul,sq_abs] at v
    linarith only [exp_le_exp.mpr t,mul_le_mul_of_nonneg_left v (exp_pos ℓ).le,
      sq_nonneg (2*a+1),sq_nonneg a]

theorem tilt_point {a ℓ d : ℝ}
    (ln : 0 ≤ L) (dn : 0 ≤ d) (h : 2*|a| ≤ ℓ)
    (u : |a-b| ≤ (1+|L|)*d) (v : (a-b)^2 ≤ L*d) (f : exp ℓ*a^4 ≤ 2*L^2*d) :
    exp (2*a) ≤ 1 + 2*b + 8*b^2 + tiltCharge L*d ∧
    b-tiltCharge L*d ≤ a := by
  have v₂ : a^2 ≤ 2*b^2 + 2*L*d := by linarith only [v,sq_nonneg (a-2*b)]
  unfold tiltCharge
  rw [abs_of_nonneg ln] at u ⊢
  constructor
  · linarith only [tilt_taylor h,(abs_le.mp u).2,v₂,f]
  · linarith only [(abs_le.mp u).1,dn,mul_nonneg ln dn,mul_nonneg (sq_nonneg L) dn]

theorem tilt_pointwise (ht : On θ I) (hi : I.card ≤ order n p)
    (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (rs : goalRate n p < tiltLimit L) :
    ∀ x : Vec p,
      exp (2*score n θ x) ≤ 1+2*rawScore n θ x+8*rawScore n θ x^2+
        tiltCharge L*(Dsize n p/n)*tiltLoad I x ∧
      rawScore n θ x-tiltCharge L*(Dsize n p/n)*tiltLoad I x ≤ score n θ x := by
  obtain ⟨d,w,r,g⟩ := tilt_small ht hi tp ln rs
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  intro x
  obtain ⟨u,v⟩ := tilt_tail ht tp ln d r x
  have f := tilt_fourth ht tp ln d w x
  rw [mul_assoc] at u v
  rw [mul_assoc (2*L^2)] at f
  rw [mul_assoc (tiltCharge L)]
  exact tilt_point ln (by unfold tiltLoad;positivity) (g x) u v f

end Osc.Retain
end HD44.Six
