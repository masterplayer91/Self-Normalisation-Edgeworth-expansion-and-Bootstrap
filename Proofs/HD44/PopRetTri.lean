import HD44.PopRetCubic
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Counts.SparseRank (order)
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}

def blend (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (I : Finset (Fin p)) (J r a : ℝ) (x : Vec p) (j : Fin p) (i : Fin (F j).count) :=
  r*V j i + a*unitRow n F I J j i x

def tri (F : Fin p → Cubic p) (d : Vec p)
    (f g h : ∀ j, Fin (F j).count → ℝ) :=
  ∑ j,d j*(∑ i,(F j).w i * (f j i * g j i * h j i))

def billTri (F : Fin p → Cubic p) (I : Finset (Fin p)) (W : ℝ)
    (f : ∀ j, Fin (F j).count → ℝ) :=
  ∀ j ∈ I,∑ i,|(F j).w i| * |f j i|^3 ≤ W

theorem blend_bill (jp : 0 < J) (bn : 0 ≤ B) (pn : 0 ≤ r) (pu : r ≤ 3)
    (an : 0 ≤ a) (au : a ≤ 1)
    (norm : ∀ j,(F j).Normalized n P A) (base : ∀ j i,|V j i| ≤ B) (x : Vec p) :
    billTri F I (major A B J) (blend n F V I J r a x) :=
  fun _ hj => mix_charge jp bn pn pu an au norm base hj x

theorem tri_price {f g h : ∀ j,Fin (F j).count → ℝ}
    (hd : On z I) (fa : billTri F I H f) (ga : billTri F I H g) (ha : billTri F I H h) :
    |tri F z f g h| ≤ (∑ j,|z j|) * (3*H) := by
  rw [tri,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  by_cases hj : j ∈ I
  · rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have a := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
      (Cubic.tri_le _ _ _ (abs_nonneg (f j i)) (abs_nonneg (g j i))
        (abs_nonneg (h j i))) (abs_nonneg ((F j).w i))
    simp only [mul_add,sum_add_distrib] at a
    simp only [abs_mul]
    linarith only [a,fa j hj,ga j hj,ha j hj]
  · simp [hd j hj]

def zTri (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j,Fin (F j).count → ℝ)
    (I : Finset (Fin p)) (J a : ℝ) (z : Vec p) (x y u : Vec p) :=
  tri F z (blend n F V I J 3 a x) (blend n F V I J 0 1 y) (blend n F V I J 0 1 u)

def rTri (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j,Fin (F j).count → ℝ)
    (I : Finset (Fin p)) (J a : ℝ) (d : Vec p) (x y u : Vec p) :=
  tri F d (blend n F V I J 1 a x) (blend n F V I J 1 a y) (blend n F V I J 1 a u)

def contact (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (I : Finset (Fin p)) (J a : ℝ) (d z : Vec p) (t : ℝ) (i : Triple m)
    (X : Rows m p) : ℂ :=
  let q := (m:ℝ)^3*√(Dsize n p)
  let f := rTri n F V I J a d (X i.1) (X i.2.1) (X i.2.2)
  let g := zTri n F V I J a z (X i.1) (X i.2.1) (X i.2.2)
  ↑(-f/q) + ↑(-t*a^2*g/q)*Complex.I

def edgePrice (n p m : ℕ) (A B J a : ℝ) (d z : Vec p) (t : ℝ) :=
  ((∑ j,|d j|) + |t| * a^2*(∑ j,|z j|)) * (3*major A B J) / ((m:ℝ)^3*√(Dsize n p))

theorem edge_bound (jp : 0 < J) (bn : 0 ≤ B) (an : 0 ≤ a) (au : a ≤ 1)
    (norm : ∀ j,(F j).Normalized n P A) (base : ∀ j i,|V j i| ≤ B)
    (hd : On r₀ I) (hz : On z I) (t : ℝ) (i : Triple m) (X : Rows m p) :
    ‖contact n F V I J a r₀ z t i X‖ ≤ edgePrice n p m A B J a r₀ z t := by
  have b (j : Fin m) := blend_bill (n:=n) (I:=I) jp bn zero_le_one
    (show (1:ℝ) ≤ 3 by norm_num) an au norm base (X j)
  have h := tri_price hd (b i.1) (b i.2.1) (b i.2.2)
  have c (j : Fin m) := blend_bill (n:=n) (I:=I) jp bn (le_refl (0:ℝ))
    (show (0:ℝ) ≤ 3 by norm_num) zero_le_one le_rfl norm base (X j)
  have k := tri_price hz (blend_bill (n:=n) (I:=I) jp bn (by norm_num : (0:ℝ) ≤ 3)
    le_rfl an au norm base (X i.1)) (c i.2.1) (c i.2.2)
  unfold contact edgePrice
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^3*√(Dsize n p)),
    abs_neg,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg a),
    ←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold rTri zTri
  linarith only [h,mul_le_mul_of_nonneg_left k (show 0 ≤ |t| * a^2 by positivity)]

end Osc.Retain
end HD44.Six
