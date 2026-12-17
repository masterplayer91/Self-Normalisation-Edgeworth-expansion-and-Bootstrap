import HD44.XHBounds
import HD44.XRMoment
import HD44.XRSum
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

def atSlot (P : RowLaw p) (n : ℕ) (j : ι → Slot p) (l : ι) (x : Vec p) :=
  (centeredSlot P n (j l) x : ℂ)

theorem atSlot_bdd (P : RowLaw p) (n : ℕ) [NeZero n] (j : ι → Slot p) (l : ι) :
    Bdd (atSlot P n j l) := by
  refine ⟨(centeredSlot_meas P n (j l)).complex_ofReal,2 * cap n p ^ degree (j l),?_,?_⟩
  · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pow_nonneg (cap_pos n p).le (degree (j l)))
  · intro x
    rw [atSlot,Complex.norm_real,Real.norm_eq_abs]
    exact centered_cap P n (j l) x

theorem raw_bdd (n : ℕ) [NeZero n] (a : Fin p → ℂ) : Bdd (raw n a) :=
  ⟨raw_meas n a, (∑ j,‖a j‖)*cap n p, mul_nonneg (by positivity) (cap_pos n p).le,
    comp_norm n le_rfl⟩

theorem atSlot_center (P : RowLaw p) (n : ℕ) [NeZero n] (j : ι → Slot p)
    (z : ι → ℂ) :
    (∫ x,mark (atSlot P n j) z x ∂(P : Measure (Vec p))) = 0 := by
  have hm (l : ι) : (∫ x, atSlot P n j l x ∂(P : Measure (Vec p))) = 0 := by
    unfold atSlot centeredSlot
    rw [integral_complex_ofReal,integral_sub (rawSlot_int P n (j l)) (integrable_const _)]
    simp
  simpa only [one_mul,hm,mul_zero,sum_const_zero] using
    (show (∫ x,mark (atSlot P n j) z x ∂(P : Measure (Vec p))) =
      ∑ l, z l * ∫ x, atSlot P n j l x ∂(P : Measure (Vec p)) from by
        simpa only [first,one_mul] using first_id (P:Measure (Vec p)) (Bdd.const 1)
          (atSlot_bdd P n j) z)

def collect (j : ι → Slot p) (z : ι → ℂ) (s : Slot p) :=
  ∑ l, if j l = s then z l else 0

theorem collect_norm {j : ι → Slot p} {z : ι → ℂ} (hz : ∀ l, ‖z l‖ ≤ R) :
    ∑ s,‖collect j z s‖ ≤ (Fintype.card ι : ℝ)*R := by
  refine (sum_le_sum (s:=univ) (fun s _ =>
    norm_sum_le (univ : Finset ι) (fun l => if j l = s then z l else 0))).trans ?_
  rw [sum_comm]
  simp only [apply_ite norm,norm_zero,sum_ite_eq,mem_univ,if_true]
  exact (sum_le_sum (fun i _ => hz i)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

theorem collect_eq (P : RowLaw p) (n : ℕ) (j : ι → Slot p) (z : ι → ℂ) :
    mark (atSlot P n j) z = allMark P n (collect j z) := by
  funext x
  simp only [mark,atSlot,allMark,collect,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:= (univ : Finset (Slot p)))]
  simp

theorem row_moments {j : ι → Slot p} {z : ι → ℂ} (n : ℕ) [NeZero n]
    (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (an : 0 ≤ A) (ha : (∑ i, ‖a i‖) ≤ A) (rn : 0 ≤ R) (hz : ∀ l, ‖z l‖ ≤ R) :
    let W := mark (atSlot P n j) z
    let B := (Fintype.card ι:ℝ)*R
    (∀ x, ‖W x‖ ≤ 2*B/Dsize n p) ∧
    (∫ x, ‖raw n a x‖*‖W x‖ ∂(P:Measure (Vec p))) ≤ momentCost M*A*B*mu n p^3 ∧
    (∫ x, ‖W x‖^2 ∂(P:Measure (Vec p))) ≤ momentCost M*B^2*mu n p^4 ∧
    (∫ x, ‖W x‖^3 ∂(P:Measure (Vec p))) ≤ momentCost M*B^3*mu n p^6 := by
  rw [collect_eq]
  exact mark_moment n mn mom an ha (mul_nonneg (Nat.cast_nonneg _) rn) (collect_norm hz)

end High
end HD44.Six.Counts.SparseRank.Pop
