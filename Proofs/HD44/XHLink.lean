import HD44.XHValid
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace High
variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}
open Mill Correction Osc.Cubic.Observed
variable {P : RowLaw p} {M k r b c d : ℝ}
variable [NeZero n] [NeZero p] {a : Fin p → ℂ}

theorem valid {j : ι → Slot p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (hp : 1 ≤ H) (lp : 1 ≤ L) (kp : 1 ≤ k) (rp : 1 ≤ (Fintype.card ι:ℝ))
    (kd : k ≤ Dsize n p) (room : (Fintype.card ι:ℝ) ≤ H*(k*Dsize n p))
    (kl : k ≤ 2*logInv n p) (ke : k^3*eps n p ≤ 1) (ha : (∑ i,‖a i‖) ≤ L*k) :
    Valid (P:Measure (Vec p)) n (fun x => Complex.exp (raw n a x)) (atSlot P n j)
      (guard H) (base M L k*k*Fintype.card ι*eps n p) (spread M H L*Fintype.card ι) := by
  intro z hz
  have h := raw_bdd n a
  have g := atSlot_bdd P n j
  have cn := comp_norm n ha
  have m := row_moments (j:=j) n mn mom
    (mul_nonneg (zero_le_one.trans lp) (zero_le_one.trans kp)) ha (guard_pos hp).le hz
  have h₁ := (first_le h g (atSlot_center P n j z) cn).trans
    (mul_le_mul_of_nonneg_left m.2.1 (exp_pos _).le)
  have h₂ := (second_le (P:Measure (Vec p)) h g z cn).trans
    (mul_le_mul_of_nonneg_left m.2.2.1 (exp_pos _).le)
  have h₃ := (tail_le (P:Measure (Vec p)) h g z cn m.1).trans
    (mul_le_mul_of_nonneg_left m.2.2.2 (exp_pos _).le)
  exact scale_price mn hp kp rp lp kd room kl ke h₁ h₂ h₃

theorem iid_eq (P : RowLaw p) (n : ℕ) [NeZero n] (j : ι → Slot p) (a : Fin p → ℂ) :
    (∫ X, numerator n (fun x => Complex.exp (raw n a x)) X *
      ∏ l, slot n (atSlot P n j) l X ∂iid (P:Measure (Vec p)) n) =
    (∫ X, Complex.exp (∑ i,raw n a (X i)) *
      ∏ l,(centered P X (j l):ℂ) ∂sample P n) := by
  have e (X : Rows n p) (l : ι) : slot n (atSlot P n j) l X = (centered P X (j l):ℂ) := by
    rw [←sum_slot P X (j l),Complex.ofReal_sum]
    rfl
  simp_rw [numerator,e,Complex.exp_sum]
  rfl

end High
end HD44.Six.Counts.SparseRank.Pop
