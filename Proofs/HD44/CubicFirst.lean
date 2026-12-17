import HD44.CubicDelete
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

namespace Cubic
variable (d : Cubic p)

variable {r : Fin d.count} {Q : Fin n → RowLaw p}

variable {d} (sc : d.Scale n P j B)
  (loc : Location n p q T) (ss : |s|=1) (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)

variable {l : Fin n}

def factorPrice (B T : ℝ) := (2+8*(exp (2*T))^2)+(1+B)
theorem weight_bd (n : ℕ) [NeZero n] (j : Fin p) (T : ℝ) :
    BD (lowWeight n T j) := (row_bd n j).add (BD.const _)

include std mom in
theorem weight_mean (j : Fin p) (T : ℝ) :
    (∫ v,(lowWeight n T j v)^2 ∂(P:Measure (Vec p))) ≤ 2+8*(exp (2*T))^2 := by
  have h := (row_bd n j).sq.int (P:Measure (Vec p))
  have a := integral_mono ((weight_bd n j T).sq.int (P:Measure (Vec p)))
    ((h.const_mul (2:ℝ)).add (integrable_const (8*(exp (2*T))^2)))
    (show ∀ v,(lowWeight n T j v)^2 ≤ 2*ampRow n j v^2 + 8*(exp (2*T))^2 by
      intro v;unfold lowWeight;nlinarith [sq_nonneg (ampRow n j v - 2*exp (2*T))])
  rw [integral_add' (h.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul] at a
  linarith only [a,clip_sq (n:=n) std mom j]

include sc
theorem row_abs (r : Fin d.count) : BD (fun v => |d.row n r v|) :=
  ⟨(d.row_m n r).abs,B,zero_le_one.trans sc.one, fun v => by simpa using cap sc r v⟩
theorem price_bd : BD (d.priceRow n) :=
  BD.sum _ (fun r => (BD.const _).mul (row_abs sc r))

include std mom in
theorem entry_pay (r : Fin d.count) (T : ℝ) :
    (∫ v,lowWeight n T j v * |d.row n r v| ∂(P:Measure (Vec p))) ≤
      factorPrice B T * mu n p ^2 := by
  let a := mu n p ^ 2
  have ap : 0 < a := pow_pos mu_pos 2
  have h := weight_bd n j T
  have g (v : Vec p) :
      a*(lowWeight n T j v * |d.row n r v|) ≤ a^2*(lowWeight n T j v)^2+d.row n r v^2 := by
    nlinarith only [sq_nonneg (a*lowWeight n T j v-|d.row n r v|),sq_abs (d.row n r v),
      sq_nonneg (a*lowWeight n T j v),sq_nonneg (d.row n r v)]
  have f := integral_mono (((h.mul (row_abs sc r)).int (P:Measure (Vec p))).const_mul a)
    (((h.sq.int _).const_mul (a^2)).add ((bounded sc r).sq.int _)) g
  rw [integral_const_mul,integral_add' ((h.sq.int _).const_mul _) ((bounded sc r).sq.int _),
    integral_const_mul] at f
  apply le_of_mul_le_mul_left _ ap
  unfold factorPrice
  unfold a at *
  linarith only [f,second sc r,mul_le_mul_of_nonneg_left (weight_mean (n:=n) std mom j T)
    (sq_nonneg (mu n p^2))]

include std mom in
theorem row_pay (T : ℝ) :
    (∫ v,lowWeight n T j v * d.priceRow n v ∂(P:Measure (Vec p))) ≤
      B * (factorPrice B T * mu n p ^2) := by
  have a (r) (_ : r ∈ univ) := (((weight_bd n j T).mul (row_abs sc r)).int
    (P:Measure (Vec p))).const_mul |d.w r|
  unfold priceRow
  simp only [mul_sum,mul_left_comm (lowWeight n T j _) |d.w _|]
  rw [integral_finset_sum _ a]
  simp only [integral_const_mul]
  have g := sum_le_sum (s:=univ) fun r _ =>
    mul_le_mul_of_nonneg_left (entry_pay sc std mom r T) (abs_nonneg (d.w r))
  rw [←sum_mul] at g
  have bn := zero_le_one.trans sc.one
  exact g.trans (mul_le_mul_of_nonneg_right sc.ad.1 (by unfold factorPrice;positivity))

include loc ss std mom in
theorem product_pay (i k l : Fin n) (z : Vec p × Vec p) :
    (∫ x,lowWeight n T j (x l) * d.priceRow n (x l) ∂indRows (tiltedRows P loc ss j i k z)) ≤
      exp (2*T) * (B * (factorPrice B T * mu n p ^2)) := by
  let Q := tiltedRows P loc ss j i k z
  have h := drift_bd loc ss j i k z l
  have f := (weight_bd n j T).mul (price_bd sc)
  have g := tilted_expectation_bound P h.1 h.2 (f.int _) (by
    intro v;unfold lowWeight ampRow priceRow
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))
  have u := extract Q l f (BD.const 1) (fun _ _ => rfl)
  simp only [mul_one,integral_const,measureReal_univ_eq_one,one_smul] at u
  exact u.le.trans (g.trans (mul_le_mul_of_nonneg_left (row_pay sc std mom T) (exp_nonneg _)))

end Cubic
end Osc
end HD44.Six
