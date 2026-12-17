import HD44.LowDynamics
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

open Perturb
open Wild45 (setAt)
variable {i l : Fin n} {y : Vec p × Vec p}

theorem frozen_eq {i k l : Fin n} (h : l=k ∨ l=i)
    (y : Vec p × Vec p) (x : Rows n p) :
    frozen i k y (setAt l x 0) = frozen i k y x := by
  funext m
  rcases h with rfl|rfl <;> unfold frozen update2 setAt <;> dsimp <;>
    split_ifs <;> simp_all

theorem covariance_cost (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)
    (loc : Location n p q T) (ss : |s|=1) (cp : 0 < c)
    (j : Fin p) (i k : Fin n) (y : Vec p × Vec p) (t : ℝ)
    (sen : Influence (indRows (tiltedRows P loc ss j i k y)) j T B
      (fun x => F j (frozen i k y x))) (l : Fin n) :
    let f := fun x => F j (frozen i k y x)
    let Q := tiltedRows P loc ss j i k y
    ∃ w : Rows n p → ℝ, Integrable w (indRows Q) ∧
      (∀ x, ‖waves s t j i k y l (x l) - Perturb.expect Q (waves s t j i k y) l‖ *
         ‖vary f t x - vary f t (setAt l x 0)‖ ≤ w x) ∧
      (∫ x,w x ∂indRows Q) ≤ (8*B/c*mu n p) * losses i k c t l / 2 := by
  intro f Q
  by_cases h : l=k ∨ l=i
  · refine ⟨fun _ => 0,integrable_const _,?_,by simp [losses,h]⟩
    intro x
    have v : f (setAt l x 0) = f x := by unfold f;rw [frozen_eq h]
    simp only [vary,v,sub_self,norm_zero,mul_zero,le_refl]
  let A := 4*t^2/√(n:ℝ)
  obtain ⟨si,su⟩ := sen l
  refine ⟨fun x => A*sensitive j T f l x,si.const_mul A,?_,?_⟩
  · intro x
    refine (mul_le_mul (centered loc ss std mom j i k l y t (x l))
      (oscillation f t x (setAt l x 0)) (norm_nonneg _) (by unfold lowWeight ampRow; positivity)).trans ?_
    unfold A sensitive
    apply le_of_eq
    conv_rhs => rw [←sq_abs t]
    ring
  · rw [integral_const_mul,losses,if_neg h]
    refine (mul_le_mul_of_nonneg_left su (by unfold A; positivity : 0 ≤ A)).trans_eq ?_
    have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    unfold A
    field_simp
    <;> ring

theorem rewrite_chi (P : RowLaw p) (loc : Location n p q T)
    (ss : |s|=1) (F : Faces n p) (j : Fin p) (i k : Fin n) (y : Vec p × Vec p) (t : ℝ) :
    χ P q T s F j i k y t = ∫ x,(∏ l,waves s t j i k y l (x l)) *
      vary (fun u => F j (frozen i k y u)) t x ∂indRows (tiltedRows P loc ss j i k y) := by
  rw [χ,actual_product loc ss,FT]
  apply integral_congr_ae
  filter_upwards with x
  have h : (∑ l,part s t j i k y l (x l)) = t*signed s j (frozen i k y x) := by
    unfold part signed;rw [←mul_sum,←mul_sum]
    change t*(s/√(n:ℝ)*(∑ l,trim (frozen i k y x) l j)) = _
    ring
  unfold offset waves vary wave
  rw [Complex.ofReal_one,one_mul,one_mul,←Complex.exp_sum,←sum_mul,←Complex.ofReal_sum,h,
    ←Complex.exp_add]
  congr 1;push_cast;ring

theorem lower_band (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < room M 1 T b ρ)
    (ss : |s|=1) (j : Fin p) (i k : Fin n) (y : Vec p × Vec p)
    (bn : 0 ≤ B) (mf : Measurable (F j))
    (sen : Influence (indRows (tiltedRows P loc ss j i k y)) j T B
      (fun x => F j (frozen i k y x)))
    (lo : 1 ≤ |t|) (hi : |t| ≤ lastFrequency (goalRate n p/q)) (h : |t| ≤ Dsize n p) :
    ‖χ P q T s F j i k y t‖ ≤ exp 2*exp (-speed b ρ T*t^2) +
      8*B/speed b ρ T*mu n p := by
  have cp := speed_pos T bp ru
  have r := (loss_range loc.small cp.le (min_le_left _ _) h).1
  have rng (l : Fin n) : 0 ≤ losses i k (speed b ρ T) t l ∧
       losses i k (speed b ρ T) t l ≤ 1 := by
    unfold losses;split
    · norm_num
    exact ⟨by positivity,r⟩
  rw [rewrite_chi P loc ss]
  let f (x : Rows n p) := F j (frozen i k y x)
  have w : Measurable (vary f t) := by
    have fm : Measurable f := mf.comp (frozen_meas i k y)
    unfold vary wave;fun_prop
  have e := accumulate (tiltedRows P loc ss j i k y) (waves_meas s t j i k y)
    (fun _ _ => (wave_norm _).le) w (fun _ => (wave_norm _).le) 0 _
    (by have := mu_pos (n:=n) (p:=p); positivity : 0 ≤ 8*B/speed b ρ T*mu n p) rng
    (linear_decay mn bp ru law loc small ss j i k y lo hi h)
    (covariance_cost law.std law.mom loc ss cp j i k y t sen) univ
  apply e.trans
  rw [←exp_add]
  apply add_le_add _ le_rfl
  apply exp_le_exp.mpr
  linarith only [sum_loss i k cp.le t,r]
end Osc
end HD44.Six
