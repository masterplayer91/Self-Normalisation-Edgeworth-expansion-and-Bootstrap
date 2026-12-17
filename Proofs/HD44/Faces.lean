import HD44.Endpoints
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

open OrdinaryWildThreeHalves.AdaptiveSieve.Crossing
open Wild45 (setAt)
variable [NeZero n] [NeZero p] {f : Rows n p → ℝ} {ω : Weights p C}

def scaledDist (c : ℝ) (f : Rows n p → ℝ) (x : Rows n p) :=
  if f x ≤ c then f x / p else 1

structure Thin (P : RowLaw p) (f : Rows n p → ℝ) (c L : ℝ) : Prop where
  meas : Measurable f
  zero : ∀ t, goalRate n p ≤ t →
    (sample P n).real {x | f x ≤ min c t} ≤ L*t/p
  one : ∀ i y t, goalRate n p ≤ t →
    (sample P n).real {x | f (setAt i x y) ≤ min c t} ≤ L*t/p
  two : ∀ i j, i ≠ j → ∀ y t, goalRate n p ≤ t →
    (sample P n).real {x | f (update2 i j (x,y)) ≤ min c t} ≤ L*t/p

theorem scale_band (l : 1 ≤ L) (Y : Rows n p → Rows n p)
    (h : ∀ t, goalRate n p ≤ t →
      (sample P n).real {x|f (Y x) ≤ min c t} ≤ L*t/p)
    (gu : goalRate n p / p ≤ r) :
    (sample P n).real {x | scaledDist c f (Y x) ≤ r} ≤ L*r := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  by_cases u : 1 ≤ r
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le l u)
  refine (measureReal_mono ?_).trans ((h (r*p) ((div_le_iff₀ pp).mp gu)).trans_eq ?_)
  · intro x hx
    change scaledDist c f (Y x) ≤ r at hx
    unfold scaledDist at hx
    split at hx
    · next e => exact le_min e ((div_le_iff₀ pp).mp hx)
    exact (u hx).elim
  field_simp;ring

theorem Thin.strip (z : Thin P f c L) (cu : c ≤ 1) (l : 1 ≤ L)
    (cn : 0 ≤ C) (mn : 0 ≤ M) :
    StripTest P (scaledDist c f) (faceSize C L M*goalRate n p/p) L := by
  have pp : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
  have a : 1 ≤ faceSize C L M :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ l) (le_add_of_nonneg_right (by positivity))
  have b := div_le_div_of_nonneg_right (le_mul_of_one_le_left
    (goal_pos (n:=n) (p:=p)).le a) (Nat.cast_nonneg p)
  refine ⟨.ite (measurableSet_le z.meas measurable_const) (z.meas.div_const _) measurable_const,
    ?_, scale_band l id z.zero b,
    fun i y _ h => scale_band l (fun x => setAt i x y) (z.one i y) (b.trans h),
    fun i j ne y _ h => scale_band l (fun x => update2 i j (x,y)) (z.two i j ne y) (b.trans h)⟩
  intro x
  unfold scaledDist;split
  · next e =>
      rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one pp),one_mul]
      exact e.trans (cu.trans pp)
  exact le_rfl

theorem hit_of_close {x : Rows n p}
    (close : f x ≤ min c (L^2*budget n 0 ω x)) :
    x ∈ hit L ω (scaledDist c f) := by
  change scaledDist c f x ≤ ∑ i,facePrice n L ω (x i)
  simp only [scaledDist,if_pos (le_min_iff.mp close).1,facePrice,←mul_sum,row_sum]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_min_iff.mp close).2 (Nat.cast_nonneg _)

theorem thin_transfer (mom : Sixth (P:Measure (Vec p)) M)
    (mn : 0 ≤ M) (cn : 0 ≤ C) (l : 1 ≤ L) (cu : c ≤ 1)
    (ω : Fin p → Weights p C) (f : Fin p → Rows n p → ℝ)
    (h : ∀ j,Thin P (f j) c L) :
    (sample P n).real {x | ∃ j, f j x ≤ min c (L^2*budget n 0 (ω j) x)} ≤
      11*L*(faceSize C L M*goalRate n p) := by
  refine (measureReal_mono ?_).trans (union_faces mom mn cn (lt_of_lt_of_le zero_lt_one l)
    ω _ (fun j => (h j).strip cu l cn mn))
  rintro x ⟨j,hj⟩
  exact Set.mem_iUnion.mpr ⟨j,hit_of_close hj⟩

end HD44.Six
