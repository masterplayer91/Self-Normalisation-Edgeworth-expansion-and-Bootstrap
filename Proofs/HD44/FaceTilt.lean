import HD44.SignedFace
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

def frozen (i k : Fin n) (y : Vec p × Vec p) (x : Rows n p) := update2 i k (x,y)

theorem frozen_meas (i k : Fin n) (y : Vec p × Vec p) : Measurable (frozen i k y) :=
  (Wild45.setAt_meas (E:=Vec p) k).comp (((Wild45.setAt_meas (E:=Vec p) i).comp
    ((measurable_id (α:=Rows n p)).prodMk (measurable_const (a:=y.1)))).prodMk
      (measurable_const (a:=y.2)))

def integralCost (P : RowLaw p) (q T s : ℝ) (F : Faces n p) (j : Fin p)
    (Y : Rows n p → Rows n p) :=
  ∫ z, Window.integrand (FT (sample P n) (offset q s F j Y) (tilt q T s j Y)) (goalRate n p) z

/-- Two actual transforms for each pair of replacements, at a single bandwidth. -/
def FourierStrips (P : RowLaw p) (q T L : ℝ) (F : Faces n p) :=
  ∀ (j : Fin p) (i k : Fin n), i ≠ k → ∀ y s, s = 1 ∨ s = -1 →
    integralCost P q T s F j (frozen i k y) ≤ L/(8*p)

def signedSide (my : Measurable Y) (mf : ∀ j,Measurable (F j))
    (pay : integralCost P q T s F j Y ≤ L/(8*p)) :
    Side (sample P n) (goalRate n p) (L/(8*p)) :=
  ⟨offset q s F j Y,tilt q T s j Y,offset_m my mf,tilt_bound my q T s j,
    fun _ => (exp_pos _).le,integrand_finite _ (offset_m my mf)
      (tilt_bound my q T s j) goal_pos,pay⟩

theorem on_side (qp : 0 < q) (my : Measurable Y) (mf : ∀ j,Measurable (F j))
    (pay : integralCost P q T s F j Y ≤ L/(8*p))
    (eq : signed s j (Y x) = score (Y x) j) (h : guard q T F j (Y x) ≤ 1) :
    x ∈ (signedSide my mf pay).active (guard q T F j (Y x)) := by
  have u : q * |score (Y x) j - F j (Y x)| ≤ guard q T F j (Y x) := le_max_left _ _
  have v : q*(q-F j (Y x))-(T+1) ≤ guard q T F j (Y x) := le_max_right _ _
  change |offset q s F j Y x| ≤ _ ∧ 1 ≤ tilt q T s j Y x
  rw [offset,abs_mul,abs_of_pos qp,tilt,eq]
  refine ⟨u,Real.one_le_exp_iff.mpr ?_⟩
  linarith only [u,v,h,mul_le_mul_of_nonneg_left (neg_le_abs (score (Y x) j-F j (Y x))) qp.le]

theorem two_of_transform (qp : 0 < q) (mf : ∀ j,Measurable (F j))
    (hc : FourierStrips P q T L F) (lp : 0 ≤ L) (cu : c ≤ 1) (j : Fin p) :
    TwoFixed P (guard q T F j) c L := by
  apply Window.two_fixed _ lp
  refine ⟨guard_meas mf,?_⟩
  intro i k ik y
  have a := hc j i k ik y 1 (.inl rfl)
  have b := hc j i k ik y (-1) (.inr rfl)
  have m := frozen_meas i k y
  refine ⟨⟨signedSide m mf a,signedSide m mf b,∅,?_,?_⟩⟩
  · rw [measureReal_empty]; exact div_nonneg (mul_nonneg lp goal_pos.le) (by positivity)
  intro x _ hx
  rcases choice_sign (frozen i k y x) j with z|z
  · exact Or.inl (on_side qp m mf a z (hx.trans cu))
  · exact Or.inr (on_side qp m mf b z (hx.trans cu))

end Correction
end HD44.Six
