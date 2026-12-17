/-
  The linear and quadratic parts of the correlation expansion in w3H0_fluct.
  The row function is centred under P and its second moment is at most
  M · (Σ |H|)² / N.  The quadratic part is split over the two halves.
-/
import SelfNormalized.Section816MeansWidths

open MeasureTheory Real Finset
open WildCountSupport.Specification (correl)

noncomputable section
namespace OrdinaryWildThreeHalves.Section813

variable {p k l N : ℕ} {P Q : ProbabilityMeasure (Vec p)} {M κ K A B : ℝ}

def rhoInfluence (P : ProbabilityMeasure (Vec p)) (j l : Fin p) (y : Vec p) : ℝ :=
  y j * y l - correl P j l * (y j ^ 2 + y l ^ 2) / 2

theorem rhoInfluence_moment (d : dataClass P M κ K) (j l : Fin p) :
    RowMoment P (rhoInfluence P j l) 0 (4 * M) := by
  have hj := rowMoment_sq d j
  have hl := rowMoment_sq d l
  have hp := rowMoment_pair d j l
  have hR : |correl P j l| ≤ 1 := by
    have uj := rowMoment_coord d j
    have ul := rowMoment_coord d l
    have h := (abs_prod_mean_le_sqrt uj.meas ul.meas uj.sq.integrable ul.sq.integrable).trans
      (mul_le_mul (Real.sqrt_le_sqrt uj.sq.le) (Real.sqrt_le_sqrt ul.sq.le)
        (sqrt_nonneg _) (sqrt_nonneg _))
    rw [← hp.mean]
    refine abs_integral_le_integral_abs.trans ?_
    simpa only [abs_mul, Real.sqrt_one, mul_one] using h
  refine ⟨by unfold rhoInfluence; fun_prop, ?_, ?_⟩
  · have hz : Integrable (fun y => y j ^ 2 + y l ^ 2) (P : Measure (Vec p)) :=
      hj.integrable.add hl.integrable
    unfold rhoInfluence
    rw [integral_sub hp.integrable ((hz.const_mul _).div_const _), integral_div,
      integral_const_mul, integral_add hj.integrable hl.integrable, hj.mean, hl.mean, hp.mean]
    ring
  · have z := ((fourth_mean d j).add (fourth_mean d l)).scale two_pos.le
    refine (z.enlarge (by linarith : 2 * (M + M) ≤ 4 * M)).dominated
      (by unfold rhoInfluence; fun_prop) (fun _ => sq_nonneg _) (fun y => ?_)
    have h1 : |y j * y l| ≤ (y j ^ 2 + y l ^ 2) / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (y j - y l), sq_nonneg (y j + y l)]
    have h2 : |correl P j l * (y j ^ 2 + y l ^ 2) / 2| ≤ (y j ^ 2 + y l ^ 2) / 2 := by
      rw [abs_div, abs_mul, abs_two, abs_of_nonneg (by positivity : 0 ≤ y j ^ 2 + y l ^ 2)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hR) two_pos.le
    have h3 : |rhoInfluence P j l y| ≤ y j ^ 2 + y l ^ 2 :=
      (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans
      (by nlinarith only [sq_nonneg (y j ^ 2 - y l ^ 2)])

theorem rhoInfluence_eq_lin (P : ProbabilityMeasure (Vec p)) (j l : Fin p)
    (x : Rows N p) :
    cSum (rhoInfluence P j l) 0 x / N = linRho x (correl P) j l := by
  unfold cSum rhoInfluence linRho
  simp only [sub_zero, sum_sub_distrib, ← sum_div, ← mul_sum, sum_add_distrib]
  ring

def rhoPhi (N : ℕ) (P : ProbabilityMeasure (Vec p)) (H : Matrix (Fin p) (Fin p) ℝ) : Vec p → ℝ :=
  linPhi N (fun e : Fin p × Fin p => rhoInfluence P e.1 e.2)
    (fun _ => 0) (fun e => H e.1 e.2 / 2)

theorem rhoPhi_moment (d : dataClass P M κ K) (H : Matrix (Fin p) (Fin p) ℝ) (N : ℕ) :
    RowMoment P (rhoPhi N P H) 0 (M * (∑ j, ∑ l, |H j l|) ^ 2 / N) := by
  have z := linPhi_moment (fun e : Fin p × Fin p => rhoInfluence_moment d e.1 e.2)
    (fun e => H e.1 e.2 / 2) N
  unfold rhoPhi
  convert z using 1
  simp only [Fintype.sum_prod_type, abs_div, abs_two, ← Finset.sum_mul, ← Finset.sum_div]
  ring

theorem rowSumH_rhoPhi (hn : 0 < N) (P : ProbabilityMeasure (Vec p)) (H : Matrix (Fin p) (Fin p) ℝ)
    (x : Rows N p) :
    Section811.rowSumH (rhoPhi N P H) x = (∑ j, ∑ l, H j l * linRho x (correl P) j l) / 2 := by
  unfold rhoPhi
  rw [rowSumH_linPhi hn, Fintype.sum_prod_type]
  simp only [rhoInfluence_eq_lin, div_mul_eq_mul_div, ← Finset.sum_div]

def quadRhoHalf (N : ℕ) (P : ProbabilityMeasure (Vec p)) (j l : Fin p) (a : Rows k p) : ℝ :=
  384 * (((cSum (fun y => y j * y l) (correl P j l) a / N) ^ 2 +
    (cSum (fun y => y j ^ 2) 1 a / N) ^ 2) + (cSum (fun y => y l ^ 2) 1 a / N) ^ 2) +
  800 * ((cSum (fun y => y j) 0 a / N) ^ 2 + (cSum (fun y => y l) 0 a / N) ^ 2)

theorem quadRhoHalf_nonneg (N : ℕ) (P : ProbabilityMeasure (Vec p)) (j l : Fin p)
    (a : Rows k p) : 0 ≤ quadRhoHalf N P j l a := by
  unfold quadRhoHalf
  positivity

theorem quadRhoHalf_measurable (N : ℕ) (P : ProbabilityMeasure (Vec p)) (j l : Fin p) :
    Measurable (quadRhoHalf (k := k) N P j l) := by
  unfold quadRhoHalf cSum
  fun_prop

theorem quadRhoHalf_mean (d : dataClass P M κ K) (h : HalfLaw P Q A B) (hk : k ≤ N)
    (j l : Fin p) : MeanLe (sample Q k) (quadRhoHalf N P j l)
      ((1152 * M + 1600) * halfCost N A B) := by
  have f := ((h.cSum_square (rowMoment_pair d j l) hk).add
    (h.cSum_square (rowMoment_sq d j) hk)).add (h.cSum_square (rowMoment_sq d l) hk)
  have g := (h.cSum_square (rowMoment_coord d j) hk).add (h.cSum_square (rowMoment_coord d l) hk)
  exact ((f.scale (by norm_num : (0:ℝ) ≤ 384)).add
    (g.scale (by norm_num : (0:ℝ) ≤ 800))).enlarge (by apply le_of_eq; ring)

theorem quadRho_le_halves (hn : 0 < k + l) (P : ProbabilityMeasure (Vec p))
    (j r : Fin p) (x : Rows (k + l) p) :
    quadRho x (correl P) j r ≤
      quadRhoHalf (k + l) P j r (WildTangentStrip.halves k l x).1 +
      quadRhoHalf (k + l) P j r (WildTangentStrip.halves k l x).2 := by
  have step (f : Vec p → ℝ) (m : ℝ) :
      ((∑ i, f (x i)) / ((k + l : ℕ) : ℝ) - m) ^ 2 ≤
      2 * (cSum f m (WildTangentStrip.halves k l x).1 / ((k + l : ℕ) : ℝ)) ^ 2 +
      2 * (cSum f m (WildTangentStrip.halves k l x).2 / ((k + l : ℕ) : ℝ)) ^ 2 := by
    rw [← AvgW.cSum_avg hn, cSum_halves, add_div]
    exact (show ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 from
      fun a b => by nlinarith [sq_nonneg (a - b)]) _ _
  have u := step (fun y => y j) 0
  have v := step (fun y => y r) 0
  rw [sub_zero] at u v
  unfold quadRho quadRhoHalf
  linarith only [u, v, step (fun y => y j * y r) (correl P j r),
    step (fun y => y j ^ 2) 1, step (fun y => y r ^ 2) 1]

end OrdinaryWildThreeHalves.Section813
