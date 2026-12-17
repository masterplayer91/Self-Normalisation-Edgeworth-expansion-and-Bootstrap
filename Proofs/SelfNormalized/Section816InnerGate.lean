/-
  Instantiating the two concentration events in the positive-level regime.
  Both probabilities are under the original data and multiplier laws.
-/
import SelfNormalized.Section816InnerClamp
import SelfNormalized.Section816InnerData

open Real MeasureTheory Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
namespace InnerCuts
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ} [NeZero n] [NeZero p] {ν : ProbabilityMeasure ℝ}
  {P : ProbabilityMeasure (Vec p)} {B C h M κ K M₆ : ℝ}
  (R : InnerCuts ν B C h) {x : Rows n p}

def τ (n p : ℕ) : ℝ := topCut n p R.cutoff

def threshold (M M₆ : ℝ) : ℝ := innerSize B C R.T₀ h M M₆

def parent (x : Rows n p) : Rows n p := clampRows (R.τ n p) x

def gate (n : ℕ) (P : ProbabilityMeasure (Vec p)) : Set (Rows n p) :=
  corrEvent P (R.τ n p) h

def good (x : Rows n p) : Set (Vec n) :=
  innerWeightSet (R.parent x) B h (10 * Real.sqrt (logSize n p))

def leverage (n p : ℕ) : ℝ := 8 * R.τ n p ^ 2 / n

theorem τ_pos (n p : ℕ) [NeZero n] [NeZero p] : 0 < R.τ n p := by
  have hD := logSize_ge_one n p
  have : 0 < logSize n p := by linarith
  have := R.cutoff_pos
  have hn := NeZero.pos n
  unfold τ topCut
  positivity

theorem leverage_pos (n p : ℕ) [NeZero n] [NeZero p] : 0 < R.leverage n p := by
  have := R.τ_pos n p
  have hn := NeZero.pos n
  unfold leverage
  positivity

theorem leverage_eq (n p : ℕ) [NeZero n] [NeZero p] :
    logSize n p * R.leverage n p = innerCap B C R.T₀ h :=
  innerCut_eq R.hB R.hC R.hT R.hh (NeZero.pos n) (logSize_ge_one n p)

theorem bounds (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) :
    400 * logSize n p ≤ (n : ℝ) ∧ 32 * (1 + M) * logSize n p ≤ (n : ℝ) * h ^ 2 ∧
      1 + 4 * |M₆| / h ≤ R.τ n p :=
  innerSize_bounds R.hB R.hC R.hT (logSize_ge_one n p) R.hh (R.τ_pos n p) (NeZero.pos n)
    (R.leverage_eq n p) hs

theorem bias (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) :
    (h + 4 * M₆ / R.τ n p ^ 4) + (h + M₆ / R.τ n p ^ 5) ^ 2 ≤ 1 / 2 :=
  innerSize_bias R.hh R.hsmall (R.bounds hs).2.2

theorem linear_range (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) :
    10 * Real.sqrt (logSize n p) ≤ Real.sqrt n / 2 ∧
    h / 2 + (10 * Real.sqrt (logSize n p) / Real.sqrt n) ^ 2 ≤ 1 / 2 :=
  innerCap_linear_range (logSize_ge_one n p) (R.bounds hs).1 (R.hsmall.trans (by norm_num))

/-- Parent concentration at the chosen threshold under the original data law. -/
theorem gate_price (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) :
    (sample P n).real (R.gate n P)ᶜ ≤ 8 * DoubleWild.rateR n p := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have hm := innerMoment_lower data.1
  have hM : 0 < M := by linarith
  have hh := R.hh
  have ht : 1 ≤ R.τ n p := (le_add_of_nonneg_right (by positivity)).trans (R.bounds hs).2.2
  obtain ⟨hg, hb⟩ := innerSize_price R.hB R.hC (logSize_ge_one n p) R.hh R.hsmall ht
    (NeZero.pos n) (R.leverage_eq n p).le (R.bounds hs).2.1
  have h₁ := hg M hM (by linarith)
  have h₂ := hg 1 one_pos (by linarith)
  have h₃ := hb (R.τ n p ^ 2) (by positivity) le_rfl
  have h₄ := hb (R.τ n p) (R.τ_pos n p) (by nlinarith)
  refine (corr_event_compl_le P data.1 hM (NeZero.pos n) (R.τ_pos n p) R.hh.le).trans ?_
  have hrate := innerCap_rate n p
  have hm₁ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) (sq_nonneg (p : ℝ))
  have hm₂ := mul_le_mul_of_nonneg_left (add_le_add h₂ h₄) (Nat.cast_nonneg (α := ℝ) p)
  have hpp : (p : ℝ) ≤ p ^ 2 := by nlinarith
  have hpp' := mul_le_mul_of_nonneg_right hpp (Real.exp_pos (-(8 * logSize n p))).le
  linarith [mul_nonneg (sq_nonneg (p : ℝ)) (Real.exp_pos (-(8 * logSize n p))).le]

/-- Conditional multiplier price for each parent in the gate. -/
theorem good_price (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) (hx : x ∈ R.gate n P) :
    (sample ν n).real (R.good x)ᶜ ≤ 6 * DoubleWild.rateR n p := by
  obtain ⟨ht, htail⟩ := innerCap_concentration R.hB R.hC (logSize_ge_one n p)
    (R.leverage_pos n p) (R.leverage_eq n p).le
  exact (innerWeightSet_price data R.weights.1 (NeZero.pos n) (R.τ_pos n p) hx
    (R.bias hs) R.hh.le (R.hsmall.trans (by norm_num)) (Real.sqrt_nonneg _) ht
    (10 * Real.sqrt (logSize n p))).trans
    ((mul_le_mul_of_nonneg_left htail (sq_nonneg _)).trans (innerCap_rate n p))

omit [NeZero n] [NeZero p] in
theorem agree (x : Rows n p) : AgreeCols x (R.parent x) (unmarkedSel R.cutoff x) :=
  clampRows_agree x R.cutoff

omit [NeZero p] in
theorem one_mem (x : Rows n p) : (1 : Vec n) ∈ R.good x :=
  innerWeightSet_one R.weights.1 (NeZero.pos n) R.hh.le (by positivity)

theorem column (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) (hx : x ∈ R.gate n P) (j : Fin p) :
    (n : ℝ) / 2 ≤ ∑ i, dev (R.parent x) i j ^ 2 ∧
    0 < ∑ i, dev (R.parent x) i j ^ 2 ∧
    ∀ i, colA (R.parent x) j i ^ 2 ≤ R.leverage n p :=
  clampRows_column data (NeZero.pos n) (R.τ_pos n p) hx (R.bias hs) j

theorem fields (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) (hx : x ∈ R.gate n P)
    {w : Vec n} (hw : w ∈ R.good x) :
    (∀ i, |w i| ≤ B) ∧ (∀ j, |quadQ (colA (R.parent x) j) w| ≤ 1 / 2) ∧
    (∀ j, |linW (colA (R.parent x) j) w| ≤ Real.sqrt n / 2) ∧
    (∀ j, |eW (R.parent x) w j j| ≤ 1 / 2) :=
  innerWeightSet_fields (NeZero.pos n) (fun j => (R.column data hs hx j).2.1) hw
    (R.hsmall.trans (by norm_num)) (R.linear_range hs).1

theorem corr (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) (hx : x ∈ R.gate n P)
    {w : Vec n} (hw : w ∈ R.good x) (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j, (∑ l, A i l * A j l) = WildCountSupport.Specification.correl P i j)
    (j l : Fin p) :
    |corrS (resample (R.parent x) w) j l - ∑ a, A j a * A l a| ≤
      4 * ((h + 4 * M₆ / R.τ n p ^ 4) + (h + M₆ / R.τ n p ^ 5) ^ 2) +
        4 * (h / 2 + (10 * Real.sqrt (logSize n p) / Real.sqrt n) ^ 2) :=
  innerWeightSet_corr data (NeZero.pos n) (R.τ_pos n p) hx (R.bias hs)
    hw (R.linear_range hs).2 A fac j l

def dmax (n p : ℕ) : ℝ := 4 * R.τ n p ^ 2

theorem dmax_le (x : Rows n p) (j : Fin p) (i : Fin n) :
    dev (R.parent x) i j ^ 2 ≤ R.dmax n p :=
  clampRows_dev_le (NeZero.pos n) (R.τ_pos n p) x j i

def stripM (x : Rows n p) (j : Fin p) : ℝ :=
  16 * B ^ 2 * R.dmax n p / (∑ i, dev (R.parent x) i j ^ 2)

theorem stripM_bounds (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) (hx : x ∈ R.gate n P) (j : Fin p) :
    0 < R.stripM x j ∧ R.stripM x j ≤ 16 * B ^ 2 * R.leverage n p := by
  obtain ⟨hl, hd, -⟩ := R.column data hs hx j
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have ht := R.τ_pos n p
  have hb := R.hB
  have : 0 < B := by linarith
  unfold stripM dmax leverage
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_div_iff₀ hd hn]
  linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ B ^ 2 * R.τ n p ^ 2)]

/-- The level, tilt and small-leverage fields of RetainedFactoryG.ofBlock. -/
theorem strip_levels (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) (hx : x ∈ R.gate n P)
    {s : ℝ} (hp : 0 < s) (hu : s ≤ C * Real.sqrt (logSize n p)) (j : Fin p) :
    R.stripM x j ≤ 1 / 4 ∧ s * Real.sqrt (R.stripM x j) ≤ R.T₀ ∧
    s * Real.sqrt (R.stripM x j) * B ≤ 1 ∧
    2 * s ^ 2 * R.stripM x j * (B ^ 2 + 1) ≤ 1 / 2 := by
  obtain ⟨h₁, h₂⟩ := R.stripM_bounds data hs hx j
  exact innerCap_levels R.hB R.hC R.hT (logSize_ge_one n p) (R.leverage_eq n p).le
    h₁.le h₂ hp hu

end InnerCuts
end Section811
end OrdinaryWildThreeHalves
