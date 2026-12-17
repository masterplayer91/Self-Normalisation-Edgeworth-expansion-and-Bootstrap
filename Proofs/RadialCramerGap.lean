import RescaleLiftGap
open MeasureTheory Real Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification

/-- The modulus of the characteristic function of the full degree-d polynomial lift. -/
def liftModulus {p d : ℕ} (P : RowLaw p) (t : (Fin p → Fin (d+1)) → ℝ) : ℝ :=
  ‖∫ x, Complex.exp (Complex.I * ((∑ e ∈ liftIndices p d, t e *
        (∏ j, (x j)^(e j : ℕ))) : ℝ)) ∂(P : Measure (Vec p))‖

private def tailValues {p : ℕ} (P : RowLaw p) (d k : ℕ) : Set ℝ :=
  insert 0 {v | ∃ t : (Fin p → Fin (d+1)) → ℝ,
    ((k:ℝ)+1)^2 ≤ ∑ e ∈ liftIndices p d,(t e)^2 ∧ v = liftModulus P t}

/-- Supremum of the characteristic modulus outside the Euclidean ball of radius k+1.
Zero gives an empty tail its natural value in the nonnegative range. -/
def liftTailModulus {p : ℕ} (P : RowLaw p) (d k : ℕ) : ℝ := sSup (tailValues P d k)

private theorem modulus_bound {p d : ℕ} (P : RowLaw p) (t : (Fin p → Fin (d+1)) → ℝ) :
    liftModulus P t ≤ 1 := by
  let f := fun x : Vec p => Complex.exp (Complex.I * ((∑ e ∈ liftIndices p d,t e *
     (∏ j,(x j)^(e j : ℕ))) : ℝ))
  have nf (x) : ‖f x‖ ≤ 1 := by
    dsimp only [f]; rw [mul_comm Complex.I]; exact (Complex.norm_exp_ofReal_mul_I _).le
  simpa [liftModulus,f] using norm_integral_le_of_norm_le_const
     (μ:=(P : Measure (Vec p))) (ae_of_all _ nf)

private theorem vals_bounded {p : ℕ} (P : RowLaw p) (d k : ℕ) : BddAbove (tailValues P d k) := by
  refine ⟨1,?_⟩
  rintro y (rfl|⟨t,_,rfl⟩)
  · norm_num
  · exact modulus_bound P t

private theorem tails_positive {p : ℕ} (P : RowLaw p) (d k : ℕ) : 0 ≤ liftTailModulus P d k :=
  le_csSup (vals_bounded P d k) (by exact Set.mem_insert 0 _)

private theorem tails_antitone {p : ℕ} (P : RowLaw p) (d : ℕ) : Antitone (liftTailModulus P d) := by
  intro k l h
  apply csSup_le (Set.insert_nonempty ..)
  intro y hy
  apply le_csSup (vals_bounded P d k)
  rcases hy with rfl|⟨t,high,rfl⟩
  · exact Set.mem_insert 0 _
  · apply Set.mem_insert_of_mem
    refine ⟨t,le_trans ?_ high,rfl⟩
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ h) _

/-- The usual radial limsup of the lifted characteristic function is less than one
iff the quantitative cutoff and margin used by the fixed-dimensional rate theorems exist. -/
theorem radial_cramer_iff {p : ℕ} (P : RowLaw p) (d : ℕ) :
    limsup (liftTailModulus P d) atTop < 1 ↔
      ∃ b ρ : ℝ, 0 < b ∧ 0 ≤ ρ ∧ ρ < 1 ∧ liftGap P d b ρ := by
  have below : BddBelow (Set.range (liftTailModulus P d)) := by
    refine ⟨0,?_⟩;rintro _ ⟨k,rfl⟩;exact tails_positive P d k
  rw [(tendsto_atTop_ciInf (tails_antitone P d) below).limsup_eq, ciInf_lt_iff below]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k+1,liftTailModulus P d k,by positivity,tails_positive P d k,hk,?_⟩
    intro t ht
    exact le_csSup (vals_bounded P d k) (Set.mem_insert_of_mem _ ⟨t,ht,rfl⟩)
  · rintro ⟨b,ρ,hb,hρ,hρ1,gap⟩
    let k:=⌈b⌉₊
    have br : b ≤ (k:ℝ)+1 := by linarith [Nat.le_ceil b]
    refine ⟨k,lt_of_le_of_lt ?_ hρ1⟩
    apply csSup_le (Set.insert_nonempty ..)
    rintro y (rfl|⟨t,high,rfl⟩)
    · exact hρ
    · exact gap t ((pow_le_pow_left₀ hb.le br 2).trans high)
end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.radial_cramer_iff
