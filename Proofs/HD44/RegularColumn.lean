import HD44.Observed
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable [NeZero n] [NeZero p]

variable {x : Rows n p}
def design (P : RowLaw p) (M : ℝ) (x : Rows n p) :=
  regular P (Hcore n p) (mu n p) (logInv n p) (coreBound n p M) x
def mult (s : ℝ) (x : Rows n p) (j : Fin p) (i : Fin n) :=
  amp n s*trim x i j

theorem core_envelope (h : Location n p s A) (x : Rows n p) (j : Fin p)
    (l : goalRate n p < 1) (i : Fin n) :
    0 ≤ mult s x j i^2 - (amp n s * core (Hcore n p) (x i j))^2 ∧
    mult s x j i^2 - (amp n s * core (Hcore n p) (x i j))^2 ≤
       (A/Dsize n p)*marked (Hcore n p) j (x i) ∧
    mult s x j i^4 ≤ (amp n s * core (Hcore n p) (x i j))^4 +
       (A/Dsize n p)^2 * marked (Hcore n p) j (x i) := by
  by_cases e : Hcore n p < |x i j|
  · have q : mult s x j i^2 ≤ A/Dsize n p := by
      have z := pow_le_pow_left₀ (abs_nonneg _) (cap_core (cut_pos (n:=n) (p:=p)).le (x i j)) 2
      rw [sq_abs] at z
      unfold mult;rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left z (sq_nonneg _)).trans (amp_sq_cap h)
    have b4 := pow_le_pow_left₀ (sq_nonneg _) q 2
    rw [←pow_mul] at b4
    simp only [marked,if_pos e,show core (Hcore n p) (x i j) = 0 from if_pos e,
      mul_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 4 ≠ 0),sub_zero,mul_one,zero_add]
    exact ⟨sq_nonneg _,q,b4⟩
  have t := not_lt.mpr ((le_of_not_gt e).trans (core_le_cut l))
  simp [mult,trim,core,marked,e,t]

theorem design_n (g : design P M x) (l : 1 ≤ logInv n p) (j : Fin p) :
    number (Hcore n p) j x ≤ (4+2*M)*Dsize n p :=
  (le_mul_of_one_le_left (num_nn _ _) l).trans (g.1 j)

theorem energy_scaled (h : Location n p s A) (std : standardRows P)
    (g : design P M x) (mn : 0 ≤ M) (l : 1 ≤ logInv n p) (rs : goalRate n p < 1)
    (j : Fin p) :
    |(∑ i,mult s x j i^2)-s^2| ≤ 2*A*(4+2*M) := by
  have v := g.2.2 j j
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have an := zero_le_one.trans h.Ap
  simp only [←sq,(std j).2,mul_one,coreBound] at v
  let u := fun i => core (Hcore n p) (x i j)
  have b : |(∑ i,(amp n s * u i)^2)-s^2| ≤ A*(4+2*M) := by
    have q := mul_le_mul_of_nonneg_left v (sq_nonneg (amp n s))
    simp_rw [mul_pow,←mul_sum]
    rw [←amp_sq h,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply le_of_mul_le_mul_left _ (mu_pos (n:=n) (p:=p))
    have z := mul_le_mul_of_nonneg_right (small_bias h) (by positivity : 0 ≤ 4+2*M)
    rw [←amp_sq h] at z
    have k := congrArg (fun y => amp n s ^2*(4+2*M)*y) (mu_sq (n:=n) (p:=p))
    dsimp [u] at *
    linarith only [q,k,mul_le_mul_of_nonneg_right z (mu_pos (n:=n) (p:=p)).le]
  have a := sum_nonneg (s:=univ) (fun i _ => (core_envelope h x j rs i).1)
  have z := sum_le_sum (s:=univ) (fun i _ => (core_envelope h x j rs i).2.1)
  rw [sum_sub_distrib] at a z
  rw [←mul_sum] at z
  have q := mul_le_mul_of_nonneg_left (design_n g l j) (by positivity : 0 ≤ A / Dsize n p)
  rw [mul_left_comm,div_mul_cancel₀ _ d.ne'] at q
  unfold number at q
  unfold u at b
  rw [abs_le] at b ⊢
  constructor <;> linarith [mul_nonneg an (by positivity : 0 ≤ 4+2*M)]

theorem fourth_scaled (h : Location n p s A)
    (g : design P M x) (l : 1 ≤ logInv n p) (rs : goalRate n p < 1) (j : Fin p) :
    Dsize n p * (∑ i,mult s x j i^4) ≤ 2*A^2*(4+2*M) := by
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have z := sum_le_sum (s:=univ) fun i _ => (core_envelope h x j rs i).2.2
  rw [sum_add_distrib,←mul_sum] at z
  simp_rw [mul_pow (amp n s),←mul_sum] at z
  have q := g.2.1 j
  rw [coreBound,←mu_sq] at q
  have e : (∑ i,core (Hcore n p) (x i j)^4) ≤ (4+2*M)*n := by
    apply le_of_mul_le_mul_left _ (pow_pos (mu_pos (n:=n) (p:=p)) 2);linarith only [q]
  have u := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ amp n s ^4)
  have b := mul_le_mul_of_nonneg_left (design_n g l j) (sq_nonneg (A/Dsize n p))
  have w : Dsize n p * ((A/Dsize n p)^2*((4+2*M)*Dsize n p)) = A^2*(4+2*M) := by
    field_simp;ring
  have posM : 0 ≤ 4+2*M := by
    apply le_of_mul_le_mul_right _ d
    exact (by simpa using (num_nn _ _).trans (design_n g l j))
  unfold number at b
  linarith only [mul_le_mul_of_nonneg_left z d.le,mul_le_mul_of_nonneg_left u d.le,
    mul_le_mul_of_nonneg_left b d.le,w,mul_le_mul_of_nonneg_right (amp_four h) posM]
end Mill

end HD44.Six
