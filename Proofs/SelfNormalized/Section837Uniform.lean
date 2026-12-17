import SelfNormalized.Section837Perturb
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
open OrdinaryWildThreeHalves.AdaptiveSieve
def exponent (κ B A a : ℝ) :=
  2 + momentCost + 1/κ + fourthFactor B + markCharge B A + |a| + B^4

theorem exponent_lb (kp : 0 < κ) (an : 0 ≤ A) (bn : 0 ≤ B) (a : ℝ) :
    2 ≤ exponent κ B A a ∧ momentCost ≤ exponent κ B A a ∧
    1/κ ≤ exponent κ B A a ∧ fourthFactor B ≤ exponent κ B A a ∧
    markCharge B A ≤ exponent κ B A a ∧ |a| ≤ exponent κ B A a ∧ B^4 ≤ exponent κ B A a := by
  have m := momentCost_one
  have r : 0 < 1/κ := by positivity
  have v : 0 < fourthFactor B := by unfold fourthFactor;positivity
  have w : 0 ≤ markCharge B A := by unfold markCharge;positivity
  unfold exponent
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [m,r,v,w,abs_nonneg a,
    show 0 ≤ B^4 by positivity]

theorem poly_ready [NeZero n] [NeZero p] (J : Finset (Fin p))
    (kp : 0 < κ) (an : 0 ≤ A) (bn : 0 ≤ B)
    (ht : |t| ≤ a*√(logSize n p)) :
    let E := exponent κ B A a
    let R := exp (E*logSize n p)
    PolyScale R n p J.card ∧ 1/κ ≤ R ∧ fourthFactor B ≤ R ∧
      markCharge B A ≤ R ∧ B^4 ≤ R ∧ Mag R 1 t := by
  intro E R
  obtain ⟨lb,mc,ik,fr,mr,am,bb⟩ := exponent_lb kp an bn a
  have de := logSize_ge_one n p
  have dp := zero_lt_one.trans_le de
  have en : 1 ≤ E := le_trans (by norm_num) lb
  have er : E ≤ R := (le_mul_of_one_le_right (zero_le_one.trans en) de).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have dr : logSize n p ≤ E*logSize n p := le_mul_of_one_le_left dp.le en
  have big (z : ℝ) (zp : 0 < z) (l : log z ≤ logSize n p) : z ≤ R := by
    simpa only [Real.exp_log zp] using exp_le_exp.mpr (l.trans dr)
  have no : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have po : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have p0 := big p (zero_lt_one.trans_le po) (by unfold logSize;linarith [log_nonneg no])
  have n0 := big n (zero_lt_one.trans_le no) (by unfold logSize;linarith [log_nonneg po])
  have js : (J.card:ℝ) ≤ p := by exact_mod_cast (J.card_le_univ.trans_eq (Fintype.card_fin p))
  refine ⟨⟨lb.trans er,mc.trans er,n0,p0,js.trans p0⟩,ik.trans er,fr.trans er,mr.trans er,
    bb.trans er,Mag.first ?_⟩
  have ge : √(logSize n p) ≤ logSize n p := Real.sqrt_le_iff.mpr
    ⟨dp.le,le_self_pow₀ de (by decide)⟩
  exact ht.trans ((mul_le_mul ((le_abs_self a).trans am) ge (sqrt_nonneg _) (zero_le_one.trans en)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))

theorem admitted_entry [NeZero n] (dd : 1 ≤ D) (rb : D^3/n ≤ b)
    (hl : 1 ≤ H) (ok : admissible (schedule H 10) (feeCol (D^3/(n:ℝ)^2) b x) J)
    (j : Fin J.card) : colRisk D x (ordered J j) ≤ 1 := by
  have q : ordered J j ∈ J := orderEmbOfFin_mem J rfl j
  have dp := zero_lt_one.trans_le dd
  have a : 1 ≤ schedule H 10 J.card := one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ (by simp))
  have h : colRisk D x (ordered J j) ≤ feeCol (D^3/(n:ℝ)^2) b x (ordered J j) := by
    unfold colRisk feeCol;linarith only [rb]
  exact (le_mul_of_one_le_left (by unfold colRisk rowFourth;positivity) a).trans
    ((mul_le_mul_of_nonneg_left h (zero_le_one.trans a)).trans (ok _ q))
#print axioms poly_ready
end OrdinaryWildThreeHalves.Calibration.Endpoints
