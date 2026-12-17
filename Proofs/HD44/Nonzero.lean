import HD44.Score
import HD44.Ac
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

variable [NeZero n] [NeZero p] {x : Rows n p} {ν : ProbabilityMeasure ℝ}

theorem core_le_cut (rs : goalRate n p < 1) : Hcore n p ≤ cutoff n p := by
  have e : eps n p < 1 := by
    by_contra! h
    rw [←rate_eq] at rs
    exact (not_le_of_gt rs) (one_le_pow₀ h)
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have id : eps n p * (mu n p * cutoff n p^2) = 1 := by
    unfold eps cutoff
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
    nlinarith only [congrArg (fun t : ℝ => t^2) (mu_sq (n:=n) (p:=p))]
  have z : Hcore n p^2 ≤ cutoff n p^2 := by
    apply le_of_mul_le_mul_left _ (mu_pos (n:=n) (p:=p))
    rw [core_id]
    exact id.symm.le.trans (mul_le_of_le_one_left
      (mul_nonneg mu_pos.le (sq_nonneg _)) e.le)
  nlinarith [cut_pos (n:=n) (p:=p)]

theorem core_exists (std : standardRows P)
    (reg : regular P (Hcore n p) (mu n p) (logInv n p) (coreBound n p M) x)
    (sm : (4+2*M)*mu n p < 1) (j : Fin p) :
    ∃ i, |x i j| ≤ Hcore n p ∧ x i j ≠ 0 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h := reg.2.2 j j
  by_contra! e
  have z (i) : core (Hcore n p) (x i j) = 0 := by
    unfold core;split
    · rfl
    next f => exact e i (le_of_not_gt f)
  simp only [z,zero_mul,sum_const_zero,(std j).2,mul_one,zero_sub,abs_neg,
    abs_of_nonneg np.le,coreBound] at h
  rw [←mu_sq] at h
  have strict := mul_lt_mul_of_pos_right sm (mul_pos np (mu_pos (n:=n) (p:=p)))
  linarith

theorem safe_of_nonzero (h : ∀ j, ∃ i,x i j ≠ 0) : safe x := by
  intro j; obtain ⟨i,e⟩ := h j
  exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_ne_zero e)
    (single_le_sum (f:=fun i => x i j ^2) (fun _ _ => sq_nonneg _) (mem_univ i)))).ne'

def supports (x : Rows n p) := ∀ j, ∃ i,x i j ≠ 0 ∧ trim x i j ≠ 0

theorem core_support (std : standardRows P)
    (reg : regular P (Hcore n p) (mu n p) (logInv n p) (coreBound n p M) x)
    (sm : (4+2*M)*mu n p < 1) (rs : goalRate n p < 1) : supports x := by
  intro j
  obtain ⟨i,b,h⟩ := core_exists std reg sm j
  refine ⟨i,h,?_⟩
  simpa only [trim,core,if_neg (not_lt.mpr (b.trans (core_le_cut rs)))] using h

theorem safe_both (h : supports x) : safe x ∧ safe (trim x) :=
  ⟨safe_of_nonzero (fun j => (h j).imp fun _ z => z.1),
   safe_of_nonzero (fun j => (h j).imp fun _ z => z.2)⟩

theorem weighted_ae (ac : (ν:Measure ℝ) ≪ volume) (h : supports x) :
    ∀ᵐ w ∂sample ν n, safe (weighted x w) ∧ safe (weighted (trim x) w) := by
  have ze : ∀ᵐ v ∂(ν:Measure ℝ), v ≠ 0 := by
    apply ac.ae_le
    change ∀ᵐ v ∂(volume : Measure ℝ), v ≠ 0
    rw [ae_iff]
    simp
  have r : ∀ᵐ w ∂sample ν n, ∀ i,w i ≠ 0 := ae_all_iff.mpr fun i =>
    (sample_row_preserving ν i).quasiMeasurePreserving.ae ze
  filter_upwards [r] with w hw
  exact ⟨safe_of_nonzero fun j => (h j).imp fun i e => mul_ne_zero (hw i) e.1,
    safe_of_nonzero fun j => (h j).imp fun i e => mul_ne_zero (hw i) e.2⟩

end HD44.Six
