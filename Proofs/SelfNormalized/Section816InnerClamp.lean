/-
  Uniform leverage and variance bounds on a bounded surrogate parent. The
  parent is clamped at exactly the cutoff used by the marking rule. This
  leaves all the columns used by kfSel unchanged, even after both resamples.
-/
import SelfNormalized.Section816InnerSample
import SelfNormalized.Section816InnerTransfer
import SelfNormalized.Section814HcorrWire
import SelfNormalized.Section814LinData

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ} {x y : Rows n p} {P : ProbabilityMeasure (Vec p)}
  {ν : ProbabilityMeasure ℝ} {B M κ K M₆ τ δ h r : ℝ}

def clampRows (τ : ℝ) (x : Rows n p) : Rows n p := fun i j => clampT τ (x i j)

theorem clampRows_corrEvent (hτ : 0 < τ) (hx : x ∈ corrEvent P τ δ) :
    clampRows τ x ∈ corrEvent P τ δ := by
  have he : ∀ z, clampT τ (clampT τ z) = clampT τ z :=
    fun z => clampT_eq τ _ (abs_clampT_le τ _ hτ.le)
  simpa only [corrEvent, Set.mem_setOf_eq, clampRows, he] using hx

theorem clampRows_agree (x : Rows n p) (c₁ : ℝ) :
    AgreeCols x (clampRows (topCut n p c₁) x) (unmarkedSel c₁ x) :=
  fun _ hj i => (clampT_eq _ _ (abs_le_of_unmarked hj i)).symm

theorem clampRows_column (data : dataClass6 P M κ K M₆) (hn : 0 < n) (hτ : 0 < τ)
    (hx : x ∈ corrEvent P τ δ)
    (hη : (δ + 4 * M₆ / τ ^ 4) + (δ + M₆ / τ ^ 5) ^ 2 ≤ 1 / 2) (j : Fin p) :
    (n : ℝ) / 2 ≤ ∑ i, dev (clampRows τ x) i j ^ 2 ∧
    0 < ∑ i, dev (clampRows τ x) i j ^ 2 ∧
    ∀ i, colA (clampRows τ x) j i ^ 2 ≤ 8 * τ ^ 2 / n := by
  have hj : ∀ i, |clampRows τ x i j| ≤ τ := fun i => abs_clampT_le τ _ hτ.le
  have hd := (corr_on_event P data hn hτ _ (clampRows_corrEvent hτ hx) hj hj hη).1
  exact ⟨hd, lt_of_lt_of_le (by positivity) hd, kept_colA_le hn _ j hτ hj hd⟩

theorem clampRows_dev_le (hn : 0 < n) (hτ : 0 < τ) (x : Rows n p) (j : Fin p) (i : Fin n) :
    dev (clampRows τ x) i j ^ 2 ≤ 4 * τ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj : ∀ k, |clampRows τ x k j| ≤ τ := fun k => abs_clampT_le τ _ hτ.le
  have hm : |(∑ k, clampRows τ x k j) / n| ≤ τ := by
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc |∑ k, clampRows τ x k j| ≤ ∑ k, |clampRows τ x k j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, τ := sum_le_sum fun k _ => hj k
      _ = τ * n := by simp [mul_comm]
  have ht : |dev (clampRows τ x) i j| ≤ 2 * τ := by
    unfold dev
    exact (abs_sub _ _).trans ((add_le_add (hj i) hm).trans (by linarith))
  rw [← sq_abs]
  nlinarith [abs_nonneg (dev (clampRows τ x) i j)]

/-- The parent clamp and the support restriction on weights incur no extra
cost beyond the concentration event. -/
def innerWeightSet (y : Rows n p) (B h r : ℝ) : Set (Vec n) :=
  wCorrEvent y univ h r ∩ weightBox n B

theorem innerWeightSet_price (data : dataClass6 P M κ K M₆) (hw : weightClass ν B)
    (hn : 0 < n) (hτ : 0 < τ) (hx : x ∈ corrEvent P τ δ)
    (hη : (δ + 4 * M₆ / τ ^ 4) + (δ + M₆ / τ ^ 5) ^ 2 ≤ 1 / 2)
    (hh : 0 ≤ h) (hle : h ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθB : θ * Real.sqrt (8 * τ ^ 2 / n) * B ≤ 1) (r : ℝ) :
    (sample ν n).real (innerWeightSet (clampRows τ x) B h r)ᶜ ≤ (p : ℝ) ^ 2 *
      (4 * Real.exp (-(h ^ 2 / (4 * ((B ^ 2 + 1) ^ 2 * (4 * (8 * τ ^ 2 / n) * 4))))) +
        2 * Real.exp (θ ^ 2 / 2 + θ ^ 3 * B ^ 3 * Real.sqrt (8 * τ ^ 2 / n) - θ * r)) := by
  have hd := clampRows_column data hn hτ hx hη
  rw [innerWeightSet, weightBox_cost hw]
  have hl : h ≤ 2 * (B ^ 2 + 1) * 4 := by nlinarith [sq_nonneg B]
  simpa only [card_univ, Fintype.card_fin] using
    wcorr_event_compl_le ν hw (weight_bound_pos hw).le (clampRows τ x) univ
      (fun j _ => (hd j).2.1) (by positivity : 0 < 8 * τ ^ 2 / (n : ℝ))
      (fun j _ => (hd j).2.2) hh hl hθ hθB (r := r)

theorem innerWeightSet_fields {w : Vec n} (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (hw : w ∈ innerWeightSet y B h r)
    (hh : h ≤ 1) (hr : r ≤ Real.sqrt n / 2) :
    (∀ i, |w i| ≤ B) ∧ (∀ j, |quadQ (colA y j) w| ≤ 1 / 2) ∧
    (∀ j, |linW (colA y j) w| ≤ Real.sqrt n / 2) ∧
    (∀ j, |eW y w j j| ≤ 1 / 2) := by
  have hQ : ∀ j, |quadQ (colA y j) w| ≤ 1 / 4 := by
    intro j
    have ht := (hw.1 j (mem_univ j) j (mem_univ j)).1
    have he : quadQ (colA y j + colA y j) w = 4 * quadQ (colA y j) w := by
      unfold quadQ
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at ht
    linarith
  have hL : ∀ j, |linW (colA y j) w| ≤ Real.sqrt n / 2 :=
    fun j => (hw.1 j (mem_univ j) j (mem_univ j)).2.2.trans hr
  exact ⟨hw.2, fun j => (hQ j).trans (by norm_num), hL,
    fun j => eW_diag_le y w j hn (hD j) (hQ j) (hL j)⟩

theorem innerWeightSet_one (hw : weightClass ν B) (hn : 0 < n) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    (1 : Vec n) ∈ innerWeightSet y B h r := by
  refine ⟨fun j _ l _ => ?_, weightBox_one hw⟩
  have hz : linW (colA y j) 1 = 0 := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hd : ∑ i, dev y i j = 0 := by
      simp [dev, sum_sub_distrib, mul_div_cancel₀ _ hn'.ne']
    simp only [linW, colA, Pi.one_apply, mul_one, ← Finset.sum_div, hd, zero_div]
  simp [quadQ, hz, hh, hr]

theorem innerWeightSet_corr (data : dataClass6 P M κ K M₆) (hn : 0 < n)
    (hτ : 0 < τ) (hx : x ∈ corrEvent P τ δ)
    (hη : (δ + 4 * M₆ / τ ^ 4) + (δ + M₆ / τ ^ 5) ^ 2 ≤ 1 / 2)
    {w : Vec n} (hw : w ∈ innerWeightSet (clampRows τ x) B h r)
    (hη₂ : h / 2 + (r / Real.sqrt n) ^ 2 ≤ 1 / 2)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j, (∑ l, A i l * A j l) = WildCountSupport.Specification.correl P i j)
    (j l : Fin p) :
    |corrS (resample (clampRows τ x) w) j l - ∑ a, A j a * A l a| ≤
      4 * ((δ + 4 * M₆ / τ ^ 4) + (δ + M₆ / τ ^ 5) ^ 2) +
        4 * (h / 2 + (r / Real.sqrt n) ^ 2) :=
  hcorr_of_events P data hn hτ _ (clampRows_corrEvent hτ hx) univ
    (fun _ _ _ => abs_clampT_le τ _ hτ.le) hη w hw.1 hη₂ A fac j (mem_univ j) l (mem_univ l)

end Section811
end OrdinaryWildThreeHalves
