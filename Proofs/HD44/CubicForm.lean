import HD44.BlockCost
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

/-- Cubics expressed as finite sums of cubes of affine functionals.
Mixed products are included by polarization. -/
structure Cubic (p : ℕ) where
  count : ℕ
  const : ℝ
  w : Fin count → ℝ
  shift : Fin count → ℝ
  a : Fin count → Index p → ℝ

namespace Cubic
variable (d : Cubic p)

def row (n : ℕ) (r : Fin d.count) (v : Vec p) := poly (d.a r) (clip n v)
def value (x : Rows n p) (r : Fin d.count) :=
  d.shift r + ∑ l,d.row n r (x l)
def face (x : Rows n p) :=
  d.const + (∑ r,d.w r * (d.value x r)^3) / √(Dsize n p)

theorem row_m (n : ℕ) [NeZero n] (r : Fin d.count) : Measurable (d.row n r) :=
  (poly_meas (d.a r)).comp clip_meas
theorem value_m (r : Fin d.count) : Measurable (fun x : Rows n p => d.value x r) :=
  measurable_const.add (Finset.measurable_sum _ (fun i _ =>
    (d.row_m n r).comp (measurable_pi_apply i)))
theorem face_m : Measurable (fun x : Rows n p => d.face x) :=
  measurable_const.add ((Finset.measurable_sum _ (fun r _ =>
    measurable_const.mul ((d.value_m r).pow_const 3))).div_const _)

def slope (x : Rows n p) (r : Fin d.count) :=
  d.w r * 3 * (d.value x r)^2 / √(Dsize n p)
def grad (x : Rows n p) (e : Index p) := ∑ r,d.slope x r * d.a r e
def base (x : Rows n p) (B : ℝ) : Prop := ∀ r, |d.value x r| ≤ B
def admissible (n : ℕ) (j : Fin p) (B : ℝ) : Prop :=
  (∑ r, |d.w r|) ≤ B ∧ (∀ r, d.a r (single j) = 0) ∧ ∀ r, mass n (d.a r) ≤ B

theorem gradient (x : Rows n p) (v : Vec p) :
    poly (d.grad x) (clip n v) = ∑ r,d.slope x r * d.row n r v := by
  simp only [poly,grad,row,sum_mul]
  rw [sum_comm]
  simp only [mul_sum,mul_assoc]

theorem gradient_bound (bn : 0 ≤ B) (ad : d.admissible n j B) (hx : d.base x B) :
    d.grad x (single j) = 0 ∧ mass n (d.grad x) ≤ 3*B^4 := by
  refine ⟨by simp [grad,ad.2.1],?_⟩
  have cp := cut_pos (n:=n) (p:=p)
  have dr : 1 ≤ √(Dsize n p) := by simpa using Real.sqrt_le_sqrt (size_lb (n:=n) (p:=p))
  calc
    _ ≤ ∑ e ∈ liftIndices p 4,(∑ r, |d.slope x r * d.a r e|) *
          HD44.Six.cutoff n p ^ deg e := by
      apply sum_le_sum; intro e _
      exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ r, |d.slope x r| * mass n (d.a r) := by
      simp only [sum_mul,abs_mul,mass,mul_sum,mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ r, |d.w r| * (3*B^3) := by
      apply sum_le_sum; intro r _
      have z : |d.slope x r| ≤ |d.w r| * 3 * B^2 := by
        rw [slope,abs_div,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (d.value x r)),
          abs_of_nonneg (sqrt_nonneg (Dsize n p)),abs_of_pos (by norm_num : (0:ℝ)<3)]
        apply (div_le_self (by positivity) dr).trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hx r) 2
      convert mul_le_mul z (ad.2.2 r) (by unfold mass;apply sum_nonneg;intros;positivity)
        (by positivity) using 1
      ring
    _ ≤ _ := by rw [←sum_mul];linarith only [mul_le_mul_of_nonneg_right ad.1 (by positivity : 0 ≤ 3*B^3)]

end Cubic
end Osc
end HD44.Six
