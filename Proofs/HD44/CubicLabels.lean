import HD44.CubicPair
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

abbrev Tags (S : Finset (Fin n)) := (↥S × ↥S) ⊕ (↥S × ↥S × ↥S)
def labels (e : Tags S) : Finset (Fin n) :=
  Sum.elim (fun h => {h.1.val,h.2.val}) (fun h => {h.1.val,h.2.1.val,h.2.2.val}) e

theorem rank_le (e : Tags S) : (labels e).card ≤ 3 := by
  rcases e with ⟨u,v⟩|⟨u,v,w⟩
  · exact (card_insert_le _ _).trans (by simp)
  · refine (card_insert_le _ _).trans ?_
    exact Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))

def errorTerm (x y : Rows n p) (e : Tags S) :=
  Sum.elim (fun h => d.pair x y h.1.val h.2.val)
    (fun h => d.tri x y h.1.val h.2.1.val h.2.2.val) e

def allowance (n p : ℕ) {S : Finset (Fin n)} (C : ℝ) (e : Tags S) :=
  Sum.elim (fun _ => C * (mu n p ^ 2)^2 / √(Dsize n p))
    (fun _ => C * (mu n p ^ 2)^3 / √(Dsize n p)) e

theorem sum_tags (S : Finset (Fin n)) (x y : Rows n p) :
    ∑ e : Tags S, d.errorTerm x y e =
    (∑ l ∈ S,∑ h ∈ S,d.pair x y l h) +
    (∑ l ∈ S,∑ h ∈ S,∑ g ∈ S,d.tri x y l h g) := by
  simp only [Tags,Fintype.sum_sum_type,Fintype.sum_prod_type,errorTerm,Sum.elim_inl,Sum.elim_inr]
  simp only [←Finset.attach_eq_univ,Finset.sum_attach,
    Finset.sum_attach S (fun a => ∑ b ∈ S,d.pair x y a b),
    Finset.sum_attach S (fun a => ∑ b ∈ S,∑ c ∈ S,d.tri x y a b c),
    show ∀ a, (∑ b ∈ S.attach,∑ c ∈ S,d.tri x y a b.val c) = _ from
      fun a => Finset.sum_attach S (fun b => ∑ c ∈ S,d.tri x y a b c)]

theorem sum_allow (S : Finset (Fin n)) (C : ℝ) :
    ∑ e : Tags S, allowance n p C e = splitCost n p S.card C := by
  simp only [Tags,Fintype.sum_sum_type,allowance,Sum.elim_inl,Sum.elim_inr,
    sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,nsmul_eq_mul,Nat.cast_mul,
    splitCost,spanSize]
  ring

theorem unchanged {x y y' : Rows n p} {e : Tags S}
    (a : ∀ l ∈ labels e,y l = y' l) :
    d.errorTerm x y e = d.errorTerm x y' e := by
  rcases e with ⟨u,v⟩|⟨u,v,w⟩
  · simp only [labels,Sum.elim_inl] at a
    simp only [errorTerm,Sum.elim_inl,pair,diff,a u.val (by simp),a v.val (by simp)]
  simp only [labels,Sum.elim_inr] at a
  simp only [errorTerm,Sum.elim_inr,tri,diff,a u.val (by simp),a v.val (by simp),a w.val (by simp)]

theorem error_m (x : Rows n p) (e : Tags S) :
    Measurable (fun y => d.errorTerm x y e) := by
  have u (r : Fin d.count) (l : Fin n) : Measurable (fun y => d.diff x y r l) :=
    ((d.row_m n r).comp (measurable_pi_apply l)).sub measurable_const
  rcases e with ⟨a,b⟩|⟨a,b,c⟩
  · exact (Finset.measurable_sum _ (fun r _ =>
      (measurable_const.mul (u r a)).mul (u r b))).neg.div_const _
  exact (Finset.measurable_sum _ (fun r _ =>
      ((measurable_const.mul (u r a)).mul (u r b)).mul (u r c))).neg.div_const _

theorem error_le {y : Rows n p} (bn : 0 ≤ B) (hn : 0 ≤ H)
    (w : (∑ r,|d.w r|) ≤ B) (hx : d.base x B)
    (u : ∀ l ∈ S, d.moved x y l H) (e : Tags S) :
    |d.errorTerm x y e| ≤ allowance n p (coeff B H) e := by
  rcases e with ⟨a,b⟩|⟨a,b,c⟩
  · exact d.pair_cost bn hn w hx (u _ a.property) (u _ b.property)
  exact d.tri_price bn hn (u _ a.property) (u _ b.property) (u _ c.property)

end Cubic
end Osc
end HD44.Six
