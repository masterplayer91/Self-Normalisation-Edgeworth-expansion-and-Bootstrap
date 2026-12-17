import HD44.FaceTilt
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Correction
open Mill
variable [NeZero n] [NeZero p] {x : Rows n p}
variable {ω : Weights p C} {j : Fin p} {q : ℝ}

open Window
variable {Y : Rows n p → Rows n p} {F : Faces n p}

open Wild45 (setAt)
theorem kept_sum (s q : ℝ) (x : Rows n p) (j : Fin p) :
    q*signed s j x = ∑ i,s*kept n q j (x i) := by
  unfold signed kept amp trim
  rw [←mul_sum,←mul_sum]
  ring

theorem kept_replace (loc : Location n p q T) (sg : |s| = 1)
    (x : Rows n p) (i : Fin n) (y : Vec p) (j : Fin p) :
    q*signed s j (setAt i x y) ≤ q*signed s j x + 2*T := by
  rw [kept_sum,kept_sum]
  have b (v : Vec p) : |s*kept n q j v| ≤ T := by
    rw [abs_mul,sg,one_mul]; exact kept_cap loc j v
  have r (k : Fin n) :
      s * kept n q j (setAt i x y k) ≤
      s * kept n q j (x k) + if k=i then 2*T else 0 := by
    by_cases hk : k=i
    · subst k
      simp only [setAt,ite_true]
      linarith only [(abs_le.mp (b y)).2,(abs_le.mp (b (x i))).1]
    · simp [setAt,hk]
  simpa only [sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true] using
    sum_le_sum (s:=univ) fun k _ => r k

def priceTilt (M T : ℝ) := exp (inflate (observedCost M T) + 5*T + 3)

theorem frozen_mgf (loc : Location n p q T) (sg : |s| = 1) (std : standardRows P)
    (mom : Sixth (P:Measure (Vec p)) M) (mn : 0 ≤ M) (j : Fin p) (i k : Fin n)
    (y : Vec p × Vec p) :
    (∫ x, tilt q T s j (frozen i k y) x ∂sample P n) ≤
      priceTilt M T * exp (-q^2/2) := by
  let Y := linear s (cutX n q j) (tags n j)
  let c := 5*T+3-q^2
  have arr := observed_array loc mom std mn j
  have z : (∫ x,exp (Mill.total Y x) ∂sample P n) ≤
      exp (q^2/2+inflate (observedCost M T)) := lin_sum arr sg
  have m : BD (Mill.total Y) := bd_total (fun i => bd_linear arr s i)
  have u : ∀ x, tilt q T s j (frozen i k y) x ≤ exp c * exp (Mill.total Y x) := by
    intro x
    rw [tilt,←exp_add,Real.exp_le_exp]
    have l := kept_replace loc sg x i y.1 j
    have r : q * signed s j (frozen i k y x) ≤ q*signed s j (setAt i x y.1)+2*T :=
      kept_replace loc sg _ k y.2 j
    have b : q*signed s j x ≤ Mill.total Y x := by
      rw [kept_sum,Mill.total]
      exact sum_le_sum fun _ _ => le_add_of_nonneg_right (mark_nn _ _)
    unfold c
    linarith only [l,r,b]
  have e := integral_mono ((tilt_bound (frozen_meas i k y) q T s j).int (sample P n))
    ((m.ex.int (sample P n)).const_mul (exp c)) u
  rw [integral_const_mul] at e
  refine (e.trans (mul_le_mul_of_nonneg_left z (exp_pos _).le)).trans_eq ?_
  rw [priceTilt,←exp_add,←exp_add]
  congr 1;unfold c;ring

end Correction
end HD44.Six
