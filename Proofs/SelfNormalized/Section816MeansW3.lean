/-
  The covariance part of the outer W3 expansion.  The half widths and
  the row shift are deterministic functions of the population parameters.
  The only column restrictions in the split are those of w3H0_fluct.
-/
import SelfNormalized.Section816MeansQuartic
import SelfNormalized.Section816MeansGate

open MeasureTheory Real Finset
open WildCountSupport.Specification (correl)

noncomputable section
namespace OrdinaryWildThreeHalves.Section813

variable {p k l N : ℕ} {P Q : ProbabilityMeasure (Vec p)} {M κ K M₆ A B t Tm : ℝ}

def centreW (N : ℕ) (t Tm : ℝ) (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ) :
    AvgW p :=
  AvgW.fsum (univ ×ˢ univ) fun e : Fin p × Fin p =>
    if e.1 ∈ Reg ∧ e.2 ∈ Reg then (covXW e.1 e.2 t 1 Tm N).smul (|H e.1 e.2| / 2)
    else AvgW.zero

theorem centreW_nonneg (N : ℕ) (t : ℝ) (ht : 0 ≤ Tm) (Reg : Finset (Fin p))
    (H : Matrix (Fin p) (Fin p) ℝ) : (centreW N t Tm Reg H).Nonneg := by
  apply AvgW.fsum_nonneg
  intro e _
  split_ifs
  · exact AvgW.smul_nonneg' (covXW_nonneg _ _ _ _ ht _) (by positivity)
  · exact ⟨fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩

def centreQuartic (ν : ProbabilityMeasure ℝ) (t : ℝ) : ℝ :=
  |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (t ^ 2 / 4 * (∫ w, w ^ 4 ∂(ν : Measure ℝ)))

theorem centreQuartic_nonneg (ν : ProbabilityMeasure ℝ) (t : ℝ) : 0 ≤ centreQuartic ν t :=
  mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity))

theorem centreHalves_bound (hn : 0 < k + l) (P : ProbabilityMeasure (Vec p))
    (H : Matrix (Fin p) (Fin p) ℝ) (x : Rows (k + l) p)
    (hm : ∀ j, |(∑ i, x i j) / ((k + l : ℕ) : ℝ)| ≤ 1)
    (hq : ∀ j, |Section811.Q0 x j j / ((k + l : ℕ) : ℝ) - 1| ≤ 1 / 12)
    {W : AvgW p} (hw : W.Nonneg) {γ : ℝ} (hg : 0 ≤ γ) :
    (∑ j, ∑ r, |H j r| * quadRho x (correl P) j r) / 2 + W.eval (popTriple P) (correl P) x +
      (∑ j, ∑ r, |H j r| * (γ * P4 x j r)) / 2 ≤
    halvesWidth (centreHalf (k + l) P H W γ) (centreHalf (k + l) P H W γ) x := by
  have z₁ := Finset.sum_le_sum fun j (_ : j ∈ univ) => Finset.sum_le_sum fun r (_ : r ∈ univ) =>
    mul_le_mul_of_nonneg_left (quadRho_le_halves hn P j r x) (abs_nonneg (H j r))
  have z₂ := AvgW.eval_le_halves hn hw (popTriple P) (correl P) x
  have z₃ := Finset.sum_le_sum fun j (_ : j ∈ univ) => Finset.sum_le_sum fun r (_ : r ∈ univ) =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P4_le_halves hn x j r hm hq) hg)
      (abs_nonneg (H j r))
  simp only [mul_add, Finset.sum_add_distrib] at z₁ z₃
  unfold halvesWidth centreHalf
  linarith only [z₁, z₂, z₃]

/-- The exact half-sample width for the covariance part of the parent centre. -/
def w3H0Half (N : ℕ) (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ) (t Tm : ℝ)
    (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ) : Rows k p → ℝ :=
  centreHalf N P H (centreW N t Tm Reg H) (centreQuartic ν t)

theorem w3H0Half_nonneg (N : ℕ) (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (t : ℝ) (ht : 0 ≤ Tm) (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ) (a : Rows k p) :
    0 ≤ w3H0Half N P ν t Tm Reg H a :=
  centreHalf_nonneg N P H (centreW_nonneg _ _ ht _ _) (centreQuartic_nonneg _ _) a

theorem w3H0Half_measurable (N : ℕ) (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (t Tm : ℝ) (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (w3H0Half (k := k) N P ν t Tm Reg H) :=
  centreHalf_measurable _ _ _ _ _

theorem w3H0Half_mean (d : Section811.dataClass6 P M κ K M₆) (h : HalfLaw P Q A B)
    (hk : k ≤ N) (ν : ProbabilityMeasure ℝ) (t : ℝ) (ht : 0 ≤ Tm)
    (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ) :
    MeanLe (sample Q k) (w3H0Half N P ν t Tm Reg H)
      (centrePrice N M M₆ A B H (centreW N t Tm Reg H) (centreQuartic ν t)) :=
  centreHalf_mean d h hk H (centreW_nonneg _ _ ht _ _) (centreQuartic_nonneg _ _)

/-- A split of the actual covariance centre into a population value, a single
centred row sum and two half widths, under the hypotheses of w3H0_fluct. -/
theorem w3H0_halves (d : dataClass P M κ K) (ν : ProbabilityMeasure ℝ)
    (hm3 : (∫ w, w ^ 3 ∂(ν : Measure ℝ)) = 1) (x : Rows (k + l) p) (hn : 0 < k + l)
    (t : ℝ) (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ) (ht : 0 ≤ Tm)
    (hlin : ∀ j r, |(∑ i, x i j) / ((k + l : ℕ) : ℝ)| ≤ 1 ∧
      |Section811.Q0 x j r / ((k + l : ℕ) : ℝ) - correl P j r| ≤ 1 / 12 ∧
      |Section811.Q0 x j j / ((k + l : ℕ) : ℝ) - 1| ≤ 1 / 12)
    (hreg : ∀ j ∈ Reg, ∀ r ∈ Reg,
      |(∑ i, x i j) / ((k + l : ℕ) : ℝ)| ≤ 1 / 8 ∧
      |(∑ i, x i j ^ 2) / ((k + l : ℕ) : ℝ) - 1| ≤ 1 / 4 ∧
      |(∑ i, x i j * x i r) / ((k + l : ℕ) : ℝ)| ≤ 2 ∧
      |(∑ i, Section811.dev x i j * Section811.dev x i r ^ 2) / ((k + l : ℕ) : ℝ)| ≤ Tm) :
    |Section811.w3H0 ν x (correl P) H (Section811.covKX ν x t Reg) (Section811.covKY ν x t Reg) -
        w3H0pop (popTriple P) t Reg H (k + l) - Section811.rowSumH (rhoPhi (k + l) P H) x| ≤
      halvesWidth (w3H0Half (k + l) P ν t Tm Reg H) (w3H0Half (k + l) P ν t Tm Reg H) x := by
  have hR (j r : Fin p) : |correl P j r| ≤ 1 := by
    have hj := rowMoment_coord d j
    have hr := rowMoment_coord d r
    have h := (abs_prod_mean_le_sqrt hj.meas hr.meas hj.sq.integrable hr.sq.integrable).trans
      (mul_le_mul (Real.sqrt_le_sqrt hj.sq.le) (Real.sqrt_le_sqrt hr.sq.le)
        (sqrt_nonneg _) (sqrt_nonneg _))
    unfold correl
    refine abs_integral_le_integral_abs.trans ?_
    simpa only [abs_mul, Real.sqrt_one, mul_one] using h
  have hm4 : 0 ≤ ∫ w, w ^ 4 ∂(ν : Measure ℝ) := integral_nonneg fun _ => by positivity
  rw [rowSumH_rhoPhi hn]
  refine (w3H0_fluct ν hm3 hm4 x hn t Reg H (correl P) (popTriple P) ht hR hlin hreg).trans ?_
  have h := centreHalves_bound hn P H x (fun j => (hlin j j).1) (fun j => (hlin j j).2.2)
    (centreW_nonneg (k + l) t ht Reg H) (centreQuartic_nonneg ν t)
  simpa only [w3H0Half, centreW, centreQuartic, mul_assoc] using h

end OrdinaryWildThreeHalves.Section813
