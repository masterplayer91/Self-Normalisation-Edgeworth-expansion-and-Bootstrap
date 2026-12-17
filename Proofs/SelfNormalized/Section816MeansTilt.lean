/- Explicit N⁻¹ bounds for the ordinary and tilted covariance-centre widths. -/
import SelfNormalized.Section816MeansPrice

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves.Section813

variable {p k l N : ℕ} {P Q : ProbabilityMeasure (Vec p)} {M κ K M₆ A B U t Tm s L σ h : ℝ}

def rhoEnergy (M : ℝ) (H : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  M * (∑ j, ∑ l, |H j l|) ^ 2

def centreNumer (M M₆ A U t Tm : ℝ) (ν : ProbabilityMeasure ℝ) (H : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (∑ j, ∑ l, |H j l|) / 2 * ((1152 * M + 1600) * U + covXPrice 1 t Tm M M₆ U +
    centreQuartic ν t * (32 * A * (M + 1)))

theorem w3H0Half_rate [NeZero p] (d : Section811.dataClass6 P M κ K M₆)
    (law : HalfLaw P Q A B) (hn : 0 < N) (hk : k ≤ N) (hD : halfCost N A B ≤ U / N)
    (ν : ProbabilityMeasure ℝ) (t : ℝ) (ht : 0 ≤ Tm) (Reg : Finset (Fin p))
    (H : Matrix (Fin p) (Fin p) ℝ) :
    MeanLe (sample Q k) (w3H0Half N P ν t Tm Reg H) (centreNumer M M₆ A U t Tm ν H / N) := by
  have hM : 0 ≤ M := (integral_nonneg (fun y : Vec p => show 0 ≤ y 0 ^ 4 by positivity)).trans
    (fourth_mean d.1 0).le
  have h6 : 0 ≤ M₆ := (integral_nonneg (fun y : Vec p => show 0 ≤ y 0 ^ 6 by positivity)).trans
    (d.2 0).2
  refine (w3H0Half_price d law hk ν t ht Reg H).enlarge ?_
  unfold centreNumer
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (w3H0Price_rate hn ht hM h6 hD) (by positivity)

/-- Drift cost in units of N⁻¹ for the two diagonal tilts. -/
def tiltNumer (N : ℕ) (M L s : ℝ) : ℝ :=
  exp (2 * L) + 8 * exp (2 * L) ^ 2 * (s + s ^ 2 / sqrt N) ^ 2 * (M + 1)

theorem tiltCost_eq (hn : 0 < N) (M L s : ℝ) :
    halfCost N (exp (2 * L)) (4 * exp (2 * L) ^ 2 *
      ((s / sqrt N + s ^ 2 / N) ^ 2 * (2 * (M + 1)))) = tiltNumer N M L s / N := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have e : s / sqrt N + s ^ 2 / N = (s + s ^ 2 / sqrt N) / sqrt N := by
    rw [add_div, div_div, Real.mul_self_sqrt hp.le]
  rw [e, div_pow, Real.sq_sqrt hp.le]
  unfold halfCost tiltNumer
  ring

def stripNumer (M M₆ L s t Tm : ℝ) (ν : ProbabilityMeasure ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (N : ℕ) : ℝ :=
  5 / 4 * centreNumer M M₆ (exp (2 * L)) (tiltNumer N M L s) t Tm ν H +
    (2 * s + 1 / s) * (tiltNumer N M L s * M) +
    s / 2 * (tiltNumer N M L s * rhoEnergy M H)

/-- The entire strip width, including self-normalization and the common row shift,
priced under the exact law from shifted_col_priced. -/
theorem w3H0Strip_rate [NeZero p] (d : Section811.dataClass6 P M κ K M₆)
    (hn : 0 < N) (hk : k ≤ N) (hs : 0 < s) (hh : 0 ≤ h) (j : Fin p)
    (hσ : σ = 1 ∨ σ = -1)
    (cap : ∀ y, |rowG (s / sqrt N) (s ^ 2 / N) σ h j y| ≤ L)
    (ν : ProbabilityMeasure ℝ) (t : ℝ) (ht : 0 ≤ Tm) (Reg : Finset (Fin p))
    (H : Matrix (Fin p) (Fin p) ℝ) :
    MeanLe (sample (rowTilt P (rowG (s / sqrt N) (s ^ 2 / N) σ h j)
        (rowG_measurable _ _ _ _ _) cap) k)
      (stripHalf N s (rhoPhi N P H) j (w3H0Half N P ν t Tm Reg H))
      (stripNumer M M₆ L s t Tm ν H N / N) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have ha : 0 ≤ s / sqrt N := by positivity
  have hb : 0 ≤ s ^ 2 / N := by positivity
  have law := HalfLaw.rowG_tilt d.1 j hh ha hb (by positivity) hσ cap
  have w := w3H0Half_rate d law hn hk (tiltCost_eq hn M L s).le ν t ht Reg H
  refine (law.stripHalf_mean d.1 hk hs (rhoPhi_moment d.1 H N) j w).enlarge ?_
  rw [tiltCost_eq hn]
  unfold stripPrice stripNumer rhoEnergy
  apply le_of_eq
  field_simp
  ring

/-- Ordinary gate and priced shifted union specialized to the covariance centre. -/
theorem w3H0_cross_union [NeZero p] (d : Section811.dataClass6 P M κ K M₆)
    (hn : 0 < k + l) (hs : 0 < s) (ν : ProbabilityMeasure ℝ) (t : ℝ)
    (ht : 0 ≤ Tm) (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ) :
    let N := k + l
    let W : Rows N p → ℝ := halvesWidth (w3H0Half N P ν t Tm Reg H) (w3H0Half N P ν t Tm Reg H)
    let R := fun x : Rows N p => Section811.rowSumH (rhoPhi N P H) x
    (sample P N).real {x | |score x + R x - s| ≤ W x} ≤
      (4 * s * centreNumer M M₆ 1 1 t Tm ν H + s ^ 2 * rhoEnergy M H) / N +
      ∑ j, (sample P N).real {x | |column x j + R x - s| ≤ W x ∧ W x + |R x| ≤ 1 / s} := by
  intro N W R
  have hD : halfCost N 1 0 ≤ 1 / N := by simp [halfCost]
  have hk := w3H0Half_rate d (HalfLaw.base P) hn (Nat.le_add_right k l) hD ν t ht Reg H
  have hl := w3H0Half_rate d (HalfLaw.base P) hn (Nat.le_add_left l k) hD ν t ht Reg H
  have z := shifted_cross_union_sq hs (rhoPhi_moment d.1 H (k + l))
    (w3H0Half_measurable _ _ _ _ _ _ _) (w3H0Half_measurable _ _ _ _ _ _ _)
    (w3H0Half_nonneg _ _ _ _ ht _ _) (w3H0Half_nonneg _ _ _ _ ht _ _) hk hl
  refine z.trans (add_le_add ?_ le_rfl)
  unfold rhoEnergy N
  exact le_of_eq (by ring)

end OrdinaryWildThreeHalves.Section813
