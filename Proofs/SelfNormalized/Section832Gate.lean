import SelfNormalized.Section832Count
import Mathlib.Data.Real.Sqrt
open Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve.Gate

/-- Singleton specialization of the retention rule from OrdinaryWildThreeHalves.
The four thresholds have been left as arguments. -/
def hit (t x : ℝ) : ℝ := if t < |x| then 1 else 0
def middle (n : ℕ) (lo mid x : ℝ) : ℝ :=
  if lo < |x| ∧ |x| ≤ mid then x^2/n else 0
def omitted {n : ℕ} (y : Fin n → ℝ) (lo mid top h : ℝ) : Prop :=
  (1 ≤ ∑ i, hit top (y i)) ∨ (2 ≤ ∑ i, hit mid (y i)) ∨
    h < ∑ i, middle n lo mid (y i)

variable {n : ℕ} {P B H d D top lo mid h : ℝ}
def sumFour (y : Fin n → ℝ) := ∑ i, y i ^ 4

/-- Algebraic form of the exact frequencyFee with positive price P,
block size k, design scale V, empirical fourth sum F and mark sum Z. -/
def fee (k P V F N Z : ℝ) :=
  (3*P+18*(V^2*(2*k)))*(8*(V^4*(16*k*(F/N)/N)+V^2*Z))

def scale (k B H : ℝ) := 6*(B+1)*(1+k)*H

theorem keep (y : Fin n → ℝ) (i : Fin n) (m : lo ≤ mid) (t : mid ≤ top)
    (hi : mid < |y i|) (u : |y i| ≤ top) (small : ∀ l, l ≠ i → |y l| ≤ lo)
    (hn : 0 ≤ h) : ¬omitted y lo mid top h := by
  have z (l) : hit top (y l) = 0 := by
    unfold hit
    by_cases e : l=i
    · rw [e,if_neg (not_lt.mpr u)]
    exact if_neg (not_lt.mpr (((small l e).trans m).trans t))
  have b (l) : hit mid (y l) = if l=i then 1 else 0 := by
    by_cases e : l=i
    · simp [e,hit,hi]
    simp only [hit,if_neg e,if_neg (not_lt.mpr ((small l e).trans m))]
  have r (l) : middle n lo mid (y l) = 0 := by
    unfold middle
    apply if_neg
    intro v
    by_cases e : l=i
    · exact not_le.mpr hi (e ▸ v.2)
    exact not_lt.mpr (small l e) v.1
  simp [omitted,z,b,r,not_lt.mpr hn]

theorem fee_floor (y : Fin n → ℝ) (i : Fin n) (pn : 0 ≤ P)
    {Z V : ℝ} (zn : 0 ≤ Z) (vn : 0 ≤ V) :
    4608*V^6*|y i|^4/(n:ℝ)^2 ≤ fee 1 P V (sumFour y) n Z := by
  have v : |y i|^4 ≤ sumFour y := by
    rw [show |y i|^4=(y i)^4 by exact Even.pow_abs (by decide : Even (4:ℕ)) _]
    exact single_le_sum (f:=fun l => (y l)^4) (fun _ _ => by positivity) (mem_univ i)
  have f : 0 ≤ sumFour y := sum_nonneg fun _ _ => by positivity
  unfold fee
  refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_left (show 0≤3*P by positivity))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (show 0 ≤ V^2*Z by positivity))
      (by norm_num : (0:ℝ)≤8)) (by positivity) (by positivity))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left v
    (show 0≤4608*V^6 by positivity)) (sq_nonneg (n:ℝ))).trans_eq ?_
  ring

/-- One admissible large row forces the old singleton gate to fail.
d measures the row in units sqrt(n/D). -/
theorem gate_fails [NeZero n] (y : Fin n → ℝ) (i : Fin n) (pn : 0 ≤ P)
    {Z : ℝ} (zn : 0 ≤ Z) (bn : 0 ≤ B) (dp : 0 < D) (dn : 0 ≤ d)
    (high : √D/8 ≤ H) (row : d*√(n:ℝ)/√D ≤ |y i|)
    (big : 1 < D*d^4) :
    1/16 < fee 1 P (scale 1 B H) (sumFour y) n Z := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hn : 0 ≤ H := (by positivity : 0 ≤ √D/8).trans high
  have sv : √D ≤ scale 1 B H := by
    unfold scale
    linarith only [high, mul_nonneg bn hn, hn]
  have hpow := mul_le_mul (pow_le_pow_left₀ (sqrt_nonneg D) sv 6)
    (pow_le_pow_left₀ (by positivity) row 4) (by positivity) (by positivity)
  have e : (√D)^6*(d*√(n:ℝ)/√D)^4 = D*d^4*(n:ℝ)^2 := by
    rw [div_pow,mul_pow,show (√D)^6=D^3 by rw [show 6=2*3 by decide,pow_mul,sq_sqrt dp.le],
      show (√D)^4=D^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt dp.le],
      show (√(n:ℝ))^4=(n:ℝ)^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt np.le]]
    field_simp;ring
  rw [e] at hpow
  refine lt_of_lt_of_le ?_ (fee_floor y i pn zn ((sqrt_nonneg _).trans sv))
  rw [lt_div_iff₀ (by positivity : 0<(n:ℝ)^2)]
  linarith only [sq_pos_of_pos np,hpow,mul_lt_mul_of_pos_right big (sq_pos_of_pos np)]
#print axioms keep
#print axioms gate_fails
end OrdinaryWildThreeHalves.AdaptiveSieve.Gate
