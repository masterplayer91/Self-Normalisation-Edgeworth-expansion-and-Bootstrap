import HD44.OneScale
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Window
open Mill
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Side (μ : Measure Ω) (r b : ℝ) where
  offset : Ω → ℝ
  wt : Ω → ℝ
  meas : Measurable offset
  bd : BD wt
  pos : ∀ x, 0 ≤ wt x
  finite : Integrable (integrand (FT μ offset wt) r)
  cost : (∫ z,integrand (FT μ offset wt) r z) ≤ b

def Side.active (D : Side μ r b) (t : ℝ) :=
  {x | |D.offset x| ≤ t ∧ 1 ≤ D.wt x}

theorem Side.bound (D : Side μ r b) (rp : 0 < r) (rt : r ≤ t) :
    μ.real (D.active t) ≤ 2*t*b :=
  by_scale D.meas D.bd D.pos ((measurableSet_le D.meas.abs measurable_const).inter
    (measurableSet_le measurable_const D.bd.m)) rp rt (fun _ h => h) D.finite D.cost

structure Certificate (μ : Measure Ω) (f : Ω → ℝ) (c L r : ℝ) (p : ℕ) where
  plus : Side μ r (L/(8*p))
  minus : Side μ r (L/(8*p))
  exc : Set Ω
  rare : μ.real exc ≤ L*r/(2*p)
  cover : ∀ x, x ∉ exc → f x ≤ c → x ∈ plus.active (f x) ∪ minus.active (f x)

theorem certified {f : Ω → ℝ} (z : Certificate μ f c L r p) (ln : 0 ≤ L)
    (rp : 0 < r) (rt : r ≤ t) :
    μ.real {x | f x ≤ min c t} ≤ L*t/p := by
  have b : {x | f x ≤ min c t} ⊆ z.exc ∪ (z.plus.active t ∪ z.minus.active t) := by
    intro x hx
    have le : f x ≤ min c t := hx
    obtain ⟨lc,lt⟩ := le_min_iff.mp le
    apply or_iff_not_imp_left.mpr
    intro h
    exact (z.cover x h lc).imp (fun a => ⟨a.1.trans lt,a.2⟩) (fun a => ⟨a.1.trans lt,a.2⟩)
  have e := z.rare.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left rt ln) (by positivity))
  refine (measureReal_mono b).trans ((measureReal_union_le _ _).trans ((add_le_add e
    ((measureReal_union_le _ _).trans (add_le_add (z.plus.bound rp rt)
    (z.minus.bound rp rt)))).trans_eq ?_))
  ring

variable [NeZero n] [NeZero p]
def faceTest (P : RowLaw p) (f : Rows n p → ℝ) (c L : ℝ) :=
  Measurable f ∧ ∀ i j : Fin n, i ≠ j → ∀ y : Vec p × Vec p,
    Nonempty (Certificate (sample P n) (fun x => f (update2 i j (x,y))) c L (goalRate n p) p)

theorem two_fixed {f : Rows n p → ℝ} (z : faceTest P f c L)
    (ln : 0 ≤ L) : TwoFixed P f c L := by
  intro i j ne y t ht
  obtain ⟨cert⟩ := z.2 i j ne y
  exact certified cert ln goal_pos ht

theorem thin {f : Rows n p → ℝ} (z : faceTest P f c L)
    (ln : 0 ≤ L) (r : goalRate n p < 1) : Thin P f c L :=
  no_freezing z.1 (two_fixed z ln) r

end Window
end HD44.Six
