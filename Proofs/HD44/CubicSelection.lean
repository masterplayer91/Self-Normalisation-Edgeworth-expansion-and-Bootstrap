import HD44.CubicRare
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

def refuse (b ρ T : ℝ) := min (1/2) (lossRate b ρ T/4)
def quota (b ρ T B : ℝ) := exp (2*T) * B^2 / refuse b ρ T

theorem quota_pos (bp : 0 < b) (ru : ρ < 1) (T : ℝ) (bp' : 0 < B) :
    0 < quota b ρ T B := by
  have z := loss_pos T bp ru;unfold quota refuse;positivity

include sc loc ss in
theorem reject (bp : 0 < b) (ru : ρ < 1) (i k : Fin n) (z : Vec p × Vec p) (l : Fin n) :
    (tiltedRows P loc ss j i k z l:Measure (Vec p)).real
      (d.gate n (quota b ρ T B))ᶜ ≤ refuse b ρ T := by
  let ν := (tiltedRows P loc ss j i k z l:Measure (Vec p))
  let f := fun r v => |d.w r| * |d.row n r v|^3
  have h := drift_bd loc ss j i k z l
  have bn := zero_lt_one.trans_le sc.one
  have u (r : Fin d.count) :
      (∫ v,f r v ∂ν) ≤ |d.w r| * (exp (2*T) * (B*(mu n p ^2)^3)) := by
    unfold f
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (tilted_expectation_bound P h.1 h.2 ((bounded3 sc r).int _)
      (fun _ => by positivity)).trans
      (mul_le_mul_of_nonneg_left (sc.moment r) (exp_nonneg _))
  have b₀ (r) (_ : r ∈ univ) : Integrable (f r) ν :=
    ((bounded3 sc r).int ν).const_mul _
  have cost := integral_finset_sum univ b₀
  have r := sum_le_sum (s:=univ) (fun r _ => u r)
  rw [←cost,←sum_mul] at r
  have v := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (show ∀ v, 0 ≤ ∑ r,f r v from fun _ => sum_nonneg fun _ _ => by unfold f;positivity))
    (integrable_finset_sum _ b₀) (quota b ρ T B * (mu n p ^2)^3)
  have a := quota_pos bp ru T bn
  have c := mu_pos (n:=n) (p:=p)
  have g : 0 < refuse b ρ T := lt_min (by norm_num) (div_pos (loss_pos T bp ru) (by norm_num))
  apply le_of_mul_le_mul_left _ (show 0 < quota b ρ T B * (mu n p ^2)^3 by positivity)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)).trans
    (v.trans (r.trans ((mul_le_mul_of_nonneg_right sc.ad.1 (by positivity)).trans_eq ?_)))
  · intro y hy
    change ¬ (∑ r, f r y) ≤ quota b ρ T B * (mu n p ^2)^3 at hy
    exact (lt_of_not_ge hy).le
  unfold quota;field_simp;ring

include sc in
theorem widen (tn : 0 ≤ T) : d.admissible n j (large B T) := by
  have bn := zero_le_one.trans sc.one
  have v : B ≤ large B T := (limit_ge bn tn).trans (le_add_of_nonneg_right (by positivity))
  exact ⟨sc.ad.1.trans v,sc.ad.2.1,fun r => (sc.ad.2.2 r).trans v⟩

end Cubic
end Osc
end HD44.Six
