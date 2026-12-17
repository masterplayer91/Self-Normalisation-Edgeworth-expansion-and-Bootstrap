import HD44.FrozenRows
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
/-- The phase may include empirical entries through degree four. Affine refers
to the dependence on the empirical entries, not on the individual rows. -/
def Additive (F : Faces n p) (H : ℝ) :=
  ∀ (j : Fin p) (s : ℝ), |s|=1 → ∃ (a : Index p → ℝ) (v : ℝ),
    mass n a ≤ H ∧ signal n a ∧ ∀ x, signed s j x - F j x =
      v + ∑ i,poly a (clip n (x i))

def χ (P : RowLaw p) (q T s : ℝ) (F : Faces n p) (j : Fin p) (i k : Fin n)
    (y : Vec p × Vec p) (t : ℝ) :=
  FT ((sample P n).tilted (exponent q T s j (frozen i k y)))
      (offset 1 s F j (frozen i k y)) (fun _ => 1) t

theorem factor_chi (P : RowLaw p) (loc : Location n p q T) (ss : |s|=1)
    (repr : ∀ x, signed s j x - F j x = v + ∑ l,poly α (clip n (x l)))
    (i k : Fin n) (y : Vec p × Vec p) (t : ℝ) :
    ‖χ P q T s F j i k y t‖ =
    ∏ l,‖phi (tiltedRows P loc ss j i k y l:Measure (Vec p))
      (fun x => testPhase n α t (plug i k y l x))‖ := by
  let Q := tiltedRows P loc ss j i k y
  let U (l : Fin n) (x : Vec p) := testPhase n α t (plug i k y l x)
  have e (x : Rows n p) :
      (↑(1:ℝ) : ℂ)*wave (t*offset 1 s F j (frozen i k y) x) =
      wave (t*v) * wave (∑ l,U l (x l)) := by
    rw [offset,one_mul,repr,mul_add,Complex.ofReal_one,one_mul]
    have r : t*(∑ l,poly α (clip n (frozen i k y x l))) = ∑ l,U l (x l) := by
      rw [mul_sum];rfl
    rw [r,wave,wave,wave,←Complex.exp_add,Complex.ofReal_add,add_mul]
  rw [χ,actual_product loc ss,FT]
  simp_rw [e]
  rw [integral_const_mul,norm_mul,wave_norm,one_mul,←norm_prod]
  exact congrArg norm (Wild45.independent_phases
    (fun l => (Q l:Measure (Vec p))) U)

theorem product_except {g : Fin n → ℝ} (gn : ∀ i, 0 ≤ g i)
    (gu : ∀ i, g i ≤ 1) (i k : Fin n) (dp : 0 ≤ d)
    (bound : ∀ l,l ≠ i → l ≠ k → g l ≤ exp (-d)) :
    (∏ l,g l) ≤ exp (2*d-n*d) := by
  have h (l : Fin n) : g l ≤ exp ((if l=i then d else 0)+(if l=k then d else 0)-d) := by
    by_cases li : l=i
    · rw [if_pos li]
      apply (gu l).trans;rw [one_le_exp_iff];split <;> linarith
    by_cases lk : l=k
    · rw [if_neg li,if_pos lk];simpa using gu l
    simpa [li,lk] using bound l li lk
  refine (prod_le_prod (fun l _ => gn l) (fun l _ => h l)).trans ?_
  rw [←Real.exp_sum,exp_le_exp]
  simp [sum_sub_distrib,sum_add_distrib,two_mul]

theorem affine_decay (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < room M H T b ρ) (add : Additive F H)
    (ss : |s|=1) (j : Fin p) (i k : Fin n) (y : Vec p × Vec p)
    (lo : 1 ≤ |t|) (hi : |t| ≤ lastFrequency (goalRate n p/q)) :
    ‖χ P q T s F j i k y t‖ ≤ exp (2*lossRate b ρ T) *
      (exp (-lossRate b ρ T*t^2) + exp (-lossRate b ρ T*n)) := by
  obtain ⟨a,v,ac,en,repr⟩ := add j s ss
  rw [factor_chi P loc ss repr]
  have cp := loss_pos T bp ru
  let c := lossRate b ρ T
  let d := c * min 1 (t^2/n)
  have dp : 0 ≤ d := mul_nonneg cp.le (by positivity)
  refine (product_except (fun _ => norm_nonneg _)
    (fun l => char_le _ _) i k dp ?_).trans ?_
  · intro l li lk
    simp only [plug,if_neg li,if_neg lk]
    exact free_gap loc ss mn hn bp ru law small ac en lo hi j i k y l
  change exp (2*d-n*d) ≤ exp (2*c)*(exp (-c*t^2)+exp (-c*n))
  have h := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (t^2/n)) cp.le
  have dc : d ≤ c := h.trans_eq (mul_one _)
  rw [mul_add,←exp_add,←exp_add]
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rcases le_total 1 (t^2/n) with u|u
  · refine (le_add_of_nonneg_left (exp_nonneg _)).trans' ?_
    unfold d; rw [min_eq_left u,mul_one,exp_le_exp];linarith
  · have e : (n:ℝ)*d = c*t^2 := by unfold d;rw [min_eq_right u];field_simp
    refine (le_add_of_nonneg_right (exp_nonneg _)).trans' ?_
    rw [exp_le_exp];linarith
end Osc
end HD44.Six
