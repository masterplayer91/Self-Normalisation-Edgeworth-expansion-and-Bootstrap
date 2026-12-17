/-
  Population linearization of the actual parent linH0.  This combines the
  covariance and edge terms and keeps the division by the Gaussian slope.
-/
import SelfNormalized.Section816MeansKappa

open MeasureTheory Real Finset
open WildCountSupport.Specification (correl)

noncomputable section
namespace OrdinaryWildThreeHalves.Section813

variable {p m k l N : ℕ} {P Q : ProbabilityMeasure (Vec p)} {M κ K M₆ A B U Tm g : ℝ}

def linH0Half (N : ℕ) (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (t Tm : ℝ) (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p))
    (d : ℕ) (g : ℝ) (a : Rows k p) : ℝ :=
  (w3H0Half N P ν t Tm Reg H a + kappaHalf N P ν t Tm D3 T d a) / g

def linH0Numer (M M₆ A U t Tm : ℝ) (ν : ProbabilityMeasure ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p))
    (d : ℕ) (g : ℝ) : ℝ :=
  (centreNumer M M₆ A U t Tm ν H + kappaNumer M M₆ A U t Tm ν D3 T d) / g

def linH0Pop (N : ℕ) (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (t : ℝ) (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p))
    (d : ℕ) (g : ℝ) : ℝ :=
  (w3H0pop (popTriple P) t Reg H N + kappaEpop ν (popTriple P) N D3 T d) / g

def linH0Row (N : ℕ) (P : ProbabilityMeasure (Vec p)) (H : Matrix (Fin p) (Fin p) ℝ)
    (g : ℝ) (y : Vec p) : ℝ := rhoPhi N P H y / g

theorem linH0Row_moment (data : dataClass P M κ K) (N : ℕ) (H : Matrix (Fin p) (Fin p) ℝ)
    (g : ℝ) : RowMoment P (linH0Row N P H g) 0 ((rhoEnergy M H / g ^ 2) / N) := by
  rw [div_right_comm]
  exact (rhoPhi_moment data H N).div g

theorem linH0Half_nonneg (N : ℕ) (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (t : ℝ) (ht : 0 ≤ Tm) (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p))
    (d : ℕ) (hg : 0 ≤ g) (a : Rows k p) : 0 ≤ linH0Half N P ν t Tm Reg H D3 T d g a :=
  div_nonneg (add_nonneg (w3H0Half_nonneg N P ν t ht Reg H a)
    (kappaHalf_nonneg N P ν t ht D3 T d a)) hg

theorem linH0Half_measurable (N : ℕ) (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (t Tm : ℝ) (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p))
    (d : ℕ) (g : ℝ) : Measurable (linH0Half (k := k) N P ν t Tm Reg H D3 T d g) :=
  ((w3H0Half_measurable N P ν t Tm Reg H).add
    (kappaHalf_measurable N P ν t Tm D3 T d)).div_const g

theorem linH0Half_rate [NeZero p] (data : Section811.dataClass6 P M κ K M₆)
    (law : HalfLaw P Q A B) (hn : 0 < N) (hk : k ≤ N) (hD : halfCost N A B = U / N)
    (ν : ProbabilityMeasure ℝ) (t : ℝ) (ht : 0 ≤ Tm) (Reg : Finset (Fin p))
    (H : Matrix (Fin p) (Fin p) ℝ) (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ)
    (T : Finset (Fin p)) (d : ℕ) (hg : 0 ≤ g) :
    MeanLe (sample Q k) (linH0Half N P ν t Tm Reg H D3 T d g)
      (linH0Numer M M₆ A U t Tm ν H D3 T d g / N) := by
  have z := ((w3H0Half_rate data law hn hk hD.le ν t ht Reg H).add
    (kappaHalf_rate data law hk hD ν t ht D3 T d)).div hg
  rw [← add_div, div_right_comm] at z
  exact z

theorem rowSumH_linH0Row (N : ℕ) (P : ProbabilityMeasure (Vec p))
    (H : Matrix (Fin p) (Fin p) ℝ) (g : ℝ) (x : Rows N p) :
    Section811.rowSumH (linH0Row N P H g) x = Section811.rowSumH (rhoPhi N P H) x / g := by
  unfold Section811.rowSumH linH0Row
  rw [← Finset.sum_div, div_right_comm]

/-- The covariance-plus-edge centre as it appears in shift_fluct. -/
def parentLinH0 (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec (m + 1))) (t : ℝ)
    (Reg : Finset (Fin (m + 1))) (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (D3 : (J : Finset (Fin (m + 1))) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin (m + 1)))
    (d : ℕ) (g : ℝ) (x : Rows N (m + 1)) : ℝ :=
  Section811.linH0 ν x (correl P) H (Section811.covKX ν x t Reg) (Section811.covKY ν x t Reg)
    (∑ i, ∫ y, Section811.refRow ν t x D3 T d i y ∂(ν : Measure ℝ)) g

/-- A single statement of the sample restrictions used by the two fluctuation estimates. -/
structure ParentColumnEvent (P : ProbabilityMeasure (Vec p)) (Tm : ℝ) (Reg : Finset (Fin p))
    (x : Rows N p) : Prop where
  lin : ∀ j r, |(∑ i, x i j) / N| ≤ 1 ∧ |Section811.Q0 x j r / N - correl P j r| ≤ 1 / 12 ∧
    |Section811.Q0 x j j / N - 1| ≤ 1 / 12
  reg : ∀ j ∈ Reg, ∀ r ∈ Reg, |(∑ i, x i j) / N| ≤ 1 / 8 ∧
    |(∑ i, x i j ^ 2) / N - 1| ≤ 1 / 4 ∧ |(∑ i, x i j * x i r) / N| ≤ 2 ∧
    |(∑ i, Section811.dev x i j * Section811.dev x i r ^ 2) / N| ≤ Tm
  tri : ∀ a b c : Fin p, |AvgW.T3 x a b c - popTriple P a b c / sqrt N| ≤
    (AvgW.triW a b c Tm N).eval (popTriple P) (correl P) x

theorem parentLinH0_halves {P : ProbabilityMeasure (Vec (m + 1))} (data : dataClass P M κ K)
    {ν : ProbabilityMeasure ℝ} {B₀ : ℝ} (hw : DoubleWild.skewWeightClass ν B₀)
    (hn : 0 < k + l) (t : ℝ) (ht : 0 ≤ Tm) (Reg : Finset (Fin (m + 1)))
    (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (D3 : (J : Finset (Fin (m + 1))) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin (m + 1)))
    (d : ℕ) (hg : 0 ≤ g) (x : Rows (k + l) (m + 1)) (hx : ParentColumnEvent P Tm Reg x) :
    |parentLinH0 ν P t Reg H D3 T d g x - linH0Pop (k + l) P ν t Reg H D3 T d g -
      Section811.rowSumH (linH0Row (k + l) P H g) x| ≤
    halvesWidth (linH0Half (k + l) P ν t Tm Reg H D3 T d g)
      (linH0Half (k + l) P ν t Tm Reg H D3 T d g) x := by
  have c := w3H0_halves data ν hw.2.1 x hn t Reg H ht hx.lin hx.reg
  have e := kappaE_halves hw P hn x (fun j => (hx.lin j j).1) (fun j => (hx.lin j j).2.2)
    t ht D3 T d hx.tri
  have z := div_le_div_of_nonneg_right ((abs_add _ _).trans (add_le_add c e)) hg
  unfold parentLinH0 Section811.linH0 linH0Pop
  rw [rowSumH_linH0Row, ← sub_div, ← sub_div, abs_div, abs_of_nonneg hg]
  refine le_trans (le_of_eq ?_) (z.trans_eq ?_)
  · congr 2
    ring
  · unfold halvesWidth linH0Half
    ring

end OrdinaryWildThreeHalves.Section813
