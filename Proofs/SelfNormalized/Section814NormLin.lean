/-
  GAP 6, part 3: linearization of the population cubic contraction in the bootstrap weights.
  The block coefficients of `y = resample x w` are `x = r (z − m)` with `z = wᵢ cᵢⱼ` (data unit
  column `c`), `m = linW(c) w / n` (centring) and `r = 1/√(1 + Q − L²/n)` (normalization).
  Replacing `x` by `z` changes the cubic contraction `cubLin` by at most
  `Σ|κ| Σ|D3| Σᵢ 3 δᵢ Mᵢ²` with `δᵢ ∝ ρ ζᵢ + 2μ`, `Mᵢ ∝ ζᵢ + μ`; the replaced contraction is a
  row sum in `w`.
-/
import SelfNormalized.Section814BlockEdge

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

theorem abs_mul3_le {a b c x y z : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) (hc : |c| ≤ z) :
    |a * b * c| ≤ x * y * z := by
  rw [abs_mul, abs_mul]
  have hx : 0 ≤ x := (abs_nonneg _).trans ha
  have hy : 0 ≤ y := (abs_nonneg _).trans hb
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hx) hc (abs_nonneg _) (mul_nonneg hx hy)

/-- Telescoping for a product of three factors. -/
theorem prod3_sub_le (f g : Fin 3 → ℝ) {M δ : ℝ} (hf : ∀ q, |f q| ≤ M) (hg : ∀ q, |g q| ≤ M)
    (hd : ∀ q, |f q - g q| ≤ δ) : |∏ q, f q - ∏ q, g q| ≤ 3 * δ * M ^ 2 := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have e : f 0 * f 1 * f 2 - g 0 * g 1 * g 2 =
      (f 0 - g 0) * f 1 * f 2 + g 0 * (f 1 - g 1) * f 2 + g 0 * g 1 * (f 2 - g 2) := by ring
  rw [e]
  have h1 := abs_mul3_le (hd 0) (hf 1) (hf 2)
  have h2 := abs_mul3_le (hg 0) (hd 1) (hf 2)
  have h3 := abs_mul3_le (hg 0) (hg 1) (hd 2)
  calc _ ≤ |(f 0 - g 0) * f 1 * f 2 + g 0 * (f 1 - g 1) * f 2| + |g 0 * g 1 * (f 2 - g 2)| :=
        abs_add _ _
    _ ≤ |(f 0 - g 0) * f 1 * f 2| + |g 0 * (f 1 - g 1) * f 2| + |g 0 * g 1 * (f 2 - g 2)| := by
        linarith [abs_add ((f 0 - g 0) * f 1 * f 2) (g 0 * (f 1 - g 1) * f 2)]
    _ ≤ δ * M * M + M * δ * M + M * M * δ := by linarith
    _ = 3 * δ * M ^ 2 := by ring

/-- **Perturbation of the cubic contraction.** -/
theorem cubLin_sub_le {n k : ℕ} (a b a' b' : Fin n → Fin k → ℝ) (κ' : Fin 4 → ℝ)
    (D3 : (Fin 3 → Fin k) → ℝ) (M δ : Fin n → ℝ)
    (hM : ∀ i j, |a i j| ≤ M i ∧ |b i j| ≤ M i ∧ |a' i j| ≤ M i ∧ |b' i j| ≤ M i)
    (hδ : ∀ i j, |a i j - a' i j| ≤ δ i ∧ |b i j - b' i j| ≤ δ i) :
    |cubLin a b κ' D3 - cubLin a' b' κ' D3| ≤
      (∑ e : Fin 4, |κ' e|) * (∑ ι, |D3 ι|) * ∑ i, 3 * δ i * M i ^ 2 := by
  unfold cubLin
  rw [← sum_sub_distrib]
  have key : ∀ i, |(∑ e : Fin 4, κ' e * ∑ ι : Fin 3 → Fin k,
      (∏ q : Fin 3, if (q : ℕ) < (e : ℕ) then a i (ι q) else b i (ι q)) * D3 ι) -
      ∑ e : Fin 4, κ' e * ∑ ι : Fin 3 → Fin k,
      (∏ q : Fin 3, if (q : ℕ) < (e : ℕ) then a' i (ι q) else b' i (ι q)) * D3 ι| ≤
      (∑ e : Fin 4, |κ' e|) * (∑ ι, |D3 ι|) * (3 * δ i * M i ^ 2) := fun i => by
    rw [← sum_sub_distrib, sum_mul, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ι _ => ?_)
    rw [← sub_mul, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine prod3_sub_le _ _ (fun q => ?_) (fun q => ?_) (fun q => ?_)
    · split_ifs
      · exact (hM i (ι q)).1
      · exact (hM i (ι q)).2.1
    · split_ifs
      · exact (hM i (ι q)).2.2.1
      · exact (hM i (ι q)).2.2.2
    · split_ifs
      · exact (hδ i (ι q)).1
      · exact (hδ i (ι q)).2
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => key i).trans ?_)
  rw [← mul_sum]

/-- **One coefficient.** With `x = r (z − m)`, `|r| ≤ 2`, `|r − 1| ≤ ρ`, `|z| + |m| ≤ 1`, the
lift coefficients `x + α x²`, `β x²` are within `(1 + 3|α| + 3|β|)(ρ|z| + 2|m|)` of their values at
`x = z`, and all four are at most `(2 + 4|α| + 4|β|)(|z| + |m|)`. -/
theorem entry_pert {z m r α β ρ : ℝ} (hr2 : |r| ≤ 2) (hr1 : |r - 1| ≤ ρ) (hzm : |z| + |m| ≤ 1) :
    |(r * (z - m) + α * (r * (z - m)) ^ 2) - (z + α * z ^ 2)| ≤
        (1 + 3 * |α| + 3 * |β|) * (ρ * |z| + 2 * |m|) ∧
      |β * (r * (z - m)) ^ 2 - β * z ^ 2| ≤ (1 + 3 * |α| + 3 * |β|) * (ρ * |z| + 2 * |m|) ∧
      |r * (z - m) + α * (r * (z - m)) ^ 2| ≤ (2 + 4 * |α| + 4 * |β|) * (|z| + |m|) ∧
      |β * (r * (z - m)) ^ 2| ≤ (2 + 4 * |α| + 4 * |β|) * (|z| + |m|) ∧
      |z + α * z ^ 2| ≤ (2 + 4 * |α| + 4 * |β|) * (|z| + |m|) ∧
      |β * z ^ 2| ≤ (2 + 4 * |α| + 4 * |β|) * (|z| + |m|) := by
  set x := r * (z - m)
  have hz0 := abs_nonneg z
  have hm0 := abs_nonneg m
  have ha0 := abs_nonneg α
  have hb0 := abs_nonneg β
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hr1
  have hz1 : |z| ≤ 1 := by linarith
  have hxz : |x - z| ≤ ρ * |z| + 2 * |m| := by
    have e : x - z = (r - 1) * z - r * m := by simp only [x]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hr1 hz0) (mul_le_mul_of_nonneg_right hr2 hm0)
  have hx : |x| ≤ 2 * (|z| + |m|) := by
    simp only [x]; rw [abs_mul]
    exact mul_le_mul hr2 ((abs_sub _ _).trans le_rfl) (abs_nonneg _) (by norm_num)
  have hx2 : |x| ≤ 2 := by linarith
  set e := ρ * |z| + 2 * |m|
  have he : 0 ≤ e := by positivity
  have hsq : |x ^ 2 - z ^ 2| ≤ 3 * e := by
    rw [show x ^ 2 - z ^ 2 = (x - z) * (x + z) by ring, abs_mul]
    have : |x + z| ≤ 3 := (abs_add _ _).trans (by linarith)
    calc |x - z| * |x + z| ≤ e * 3 := mul_le_mul hxz this (abs_nonneg _) he
      _ = 3 * e := by ring
  have hxsq : |x ^ 2| ≤ 2 * (2 * (|z| + |m|)) := by
    rw [abs_pow, sq]
    exact mul_le_mul hx2 hx (abs_nonneg _) (by norm_num)
  have hzsq : |z ^ 2| ≤ |z| := by
    rw [abs_pow, sq]; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : (x + α * x ^ 2) - (z + α * z ^ 2) = (x - z) + α * (x ^ 2 - z ^ 2) := by ring
    rw [e1]
    refine (abs_add _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hsq ha0
    nlinarith
  · rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left hsq hb0
    nlinarith
  · refine (abs_add _ _).trans ?_
    rw [abs_mul α]
    have := mul_le_mul_of_nonneg_left hxsq ha0
    nlinarith
  · rw [abs_mul β]
    have := mul_le_mul_of_nonneg_left hxsq hb0
    nlinarith
  · refine (abs_add _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hzsq ha0
    nlinarith
  · rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hzsq hb0
    nlinarith

variable {n p : ℕ}

/-- The third and fourth moment constants of the lift. -/
def m3c (ν : ProbabilityMeasure ℝ) : ℝ := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
def σc (ν : ProbabilityMeasure ℝ) : ℝ :=
  Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)

/-- Reference (uncentred, unnormalized) block coefficients: row `i` depends on `wᵢ` only. -/
def refA (ν : ProbabilityMeasure ℝ) (x : Rows n p) (J : Finset (Fin p)) (s : ℝ) (w : Vec n) :
    Fin n → Fin J.card → ℝ := fun i l =>
  w i * colA x (enumJ J l) i + (-(s * m3c ν) / 2) * (w i * colA x (enumJ J l) i) ^ 2

def refB (ν : ProbabilityMeasure ℝ) (x : Rows n p) (J : Finset (Fin p)) (s : ℝ) (w : Vec n) :
    Fin n → Fin J.card → ℝ := fun i l =>
  (-(σc ν * s) / 2) * (w i * colA x (enumJ J l) i) ^ 2

theorem dev_resample_colA (x : Rows n p) (w : Vec n) (i : Fin n) (j : Fin p)
    (hD : 0 < ∑ k, dev x k j ^ 2) :
    dev (resample x w) i j = Real.sqrt (∑ k, dev x k j ^ 2) *
      (w i * colA x j i - linW (colA x j) w / n) := by
  have e : dev (resample x w) i j = w i * dev x i j - (∑ k, w k * dev x k j) / n := by
    unfold dev; rfl
  have hs : 0 < Real.sqrt (∑ k, dev x k j ^ 2) := Real.sqrt_pos.mpr hD
  have hc : ∀ k, dev x k j = Real.sqrt (∑ k, dev x k j ^ 2) * colA x j k := fun k => by
    unfold colA; field_simp
  rw [e, mul_sub, linW]
  congr 1
  · rw [hc i]; ring
  · rw [mul_div_assoc', mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [hc k]; ring

/-- The normalization ratio `√D / √(Σ dev(y)²)`. -/
theorem ratio_bounds {Q L2 : ℝ} (hQ : |Q| + L2 ≤ 1 / 2) (hL : 0 ≤ L2) :
    |1 / Real.sqrt (1 + Q - L2)| ≤ 2 ∧
      |1 / Real.sqrt (1 + Q - L2) - 1| ≤ 2 * (|Q| + L2) := by
  have hQ1 : -(1/2) ≤ Q := by linarith [neg_abs_le Q]
  have hQ2 : Q ≤ 1 / 2 := by linarith [le_abs_self Q]
  set v := 1 + Q - L2
  have hv : 1 / 2 ≤ v := by simp only [v]; linarith [neg_abs_le Q]
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
  have hsv2 : (1 : ℝ) / 2 ≤ Real.sqrt v := by
    rw [show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0.le
  refine ⟨?_, ?_⟩
  · rw [abs_of_pos (div_pos one_pos hsv), div_le_iff₀ hsv]; linarith
  · rw [show 1 / Real.sqrt v - 1 = (1 - v) / (Real.sqrt v * (1 + Real.sqrt v)) by
      field_simp; nlinarith]
    have hden : 0 < Real.sqrt v * (1 + Real.sqrt v) := mul_pos hsv (by linarith)
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have h1 : |1 - v| ≤ |Q| + L2 := by
      rw [show 1 - v = -Q + L2 by simp only [v]; ring]
      refine (abs_add _ _).trans ?_; rw [abs_neg, abs_of_nonneg hL]
    have h2 : 3 / 4 ≤ Real.sqrt v * (1 + Real.sqrt v) := by nlinarith
    have h3 : 0 ≤ |Q| + L2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- `1 + Q − L²/n` of column `j`. -/
def vRes (x : Rows n p) (w : Vec n) (j : Fin p) : ℝ :=
  1 + quadQ (colA x j) w - linW (colA x j) w ^ 2 / n

theorem lift_resample_eq (ν : ProbabilityMeasure ℝ) (x : Rows n p) (w : Vec n) (s : ℝ) {k : ℕ}
    (e : Fin k → Fin p) (l : Fin k) (i : Fin n) (hn : 0 < n)
    (hD : 0 < ∑ k, dev x k (e l) ^ 2) (hv : 0 < vRes x w (e l)) :
    gvA ν (liftA (resample x w) e) (liftR (resample x w) e s) i l =
        (1 / Real.sqrt (vRes x w (e l))) * (w i * colA x (e l) i - linW (colA x (e l)) w / n) +
        (-(s * m3c ν) / 2) * ((1 / Real.sqrt (vRes x w (e l))) *
          (w i * colA x (e l) i - linW (colA x (e l)) w / n)) ^ 2 ∧
      gvB ν (liftR (resample x w) e s) i l =
        (-(σc ν * s) / 2) * ((1 / Real.sqrt (vRes x w (e l))) *
          (w i * colA x (e l) i - linW (colA x (e l)) w / n)) ^ 2 := by
  set j := e l
  set D := ∑ k, dev x k j ^ 2
  set v := vRes x w j
  set u := w i * colA x j i - linW (colA x j) w / n
  have hN : ∑ k, dev (resample x w) k j ^ 2 = D * v := by
    rw [sum_dev_resample x w j hn hD]; simp only [v, vRes, D]; ring
  have hdv : dev (resample x w) i j = Real.sqrt D * u := dev_resample_colA x w i j hD
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hA : liftA (resample x w) e l i = (1 / Real.sqrt v) * u := by
    unfold liftA
    rw [hN, hdv, Real.sqrt_mul hD.le]
    field_simp
    ring
  have hR : liftR (resample x w) e s l i = (-s / 2) * ((1 / Real.sqrt v) * u) ^ 2 := by
    unfold liftR
    rw [hN, hdv, mul_pow, mul_pow, Real.sq_sqrt hD.le, div_pow, Real.sq_sqrt hv.le]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · unfold gvA m3c; rw [hA, hR]; ring
  · unfold gvB σc; rw [hR]; ring

/-- **Block linearization of the cubic contraction in the weights.** -/
theorem cubLin_lin (ν : ProbabilityMeasure ℝ) (x : Rows n p) (w : Vec n) (s : ℝ)
    (J : Finset (Fin p)) (κ' : Fin 4 → ℝ) (D3 : (Fin 3 → Fin J.card) → ℝ) (hn : 0 < n)
    (hD : ∀ j ∈ J, 0 < ∑ k, dev x k j ^ 2)
    (hgood : ∀ j ∈ J, |quadQ (colA x j) w| + linW (colA x j) w ^ 2 / n ≤ 1 / 2)
    (ζ : Fin n → ℝ) {μ ρ : ℝ}
    (hζ : ∀ i, ∀ j ∈ J, |w i * colA x j i| ≤ ζ i)
    (hμ : ∀ j ∈ J, |linW (colA x j) w / n| ≤ μ)
    (hρ : ∀ j ∈ J, 2 * (|quadQ (colA x j) w| + linW (colA x j) w ^ 2 / n) ≤ ρ)
    (h1 : ∀ i, ζ i + μ ≤ 1) (hρ0 : 0 ≤ ρ) :
    |cubLin (gvA ν (liftA (resample x w) (enumJ J)) (liftR (resample x w) (enumJ J) s))
          (gvB ν (liftR (resample x w) (enumJ J) s)) κ' D3 -
        cubLin (refA ν x J s w) (refB ν x J s w) κ' D3| ≤
      (∑ e : Fin 4, |κ' e|) * (∑ ι, |D3 ι|) *
        ∑ i, 3 * ((1 + 3 * |-(s * m3c ν) / 2| + 3 * |-(σc ν * s) / 2|) * (ρ * ζ i + 2 * μ)) *
          ((2 + 4 * |-(s * m3c ν) / 2| + 4 * |-(σc ν * s) / 2|) * (ζ i + μ)) ^ 2 := by
  set α := -(s * m3c ν) / 2
  set β := -(σc ν * s) / 2
  have hC1 : 0 ≤ 1 + 3 * |α| + 3 * |β| := by positivity
  have hC2 : 0 ≤ 2 + 4 * |α| + 4 * |β| := by positivity
  refine cubLin_sub_le _ _ _ _ κ' D3 (fun i => (2 + 4 * |α| + 4 * |β|) * (ζ i + μ))
    (fun i => (1 + 3 * |α| + 3 * |β|) * (ρ * ζ i + 2 * μ)) ?_ ?_ |>.trans (le_of_eq ?_)
  rotate_left 2
  · rfl
  all_goals intro i l
  all_goals
    have hj : enumJ J l ∈ J := Finset.orderEmbOfFin_mem J rfl l
    set j := enumJ J l with hjdef
    have hg := hgood j hj
    have hL0 : 0 ≤ linW (colA x j) w ^ 2 / n := by positivity
    have hv : 0 < vRes x w j := by
      unfold vRes; linarith [neg_abs_le (quadQ (colA x j) w)]
    obtain ⟨eA, eB⟩ := lift_resample_eq ν x w s (enumJ J) l i hn (hD j hj) hv
    have hrb := ratio_bounds hg hL0
    have hvr : vRes x w j = 1 + quadQ (colA x j) w - linW (colA x j) w ^ 2 / n := rfl
    rw [← hvr] at hrb
    have hzm : |w i * colA x j i| + |linW (colA x j) w / n| ≤ 1 :=
      (add_le_add (hζ i j hj) (hμ j hj)).trans (h1 i)
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := entry_pert (α := α) (β := β) hrb.1 hrb.2 hzm
    have hz := hζ i j hj
    have hm := hμ j hj
    have hr := hρ j hj
    have hz0 := abs_nonneg (w i * colA x j i)
    have hm0' := abs_nonneg (linW (colA x j) w / n)
    have mono1 : (1 + 3 * |α| + 3 * |β|) * (2 * (|quadQ (colA x j) w| +
        linW (colA x j) w ^ 2 / n) * |w i * colA x j i| + 2 * |linW (colA x j) w / n|) ≤
        (1 + 3 * |α| + 3 * |β|) * (ρ * ζ i + 2 * μ) := by
      refine mul_le_mul_of_nonneg_left ?_ hC1
      have : 2 * (|quadQ (colA x j) w| + linW (colA x j) w ^ 2 / n) * |w i * colA x j i| ≤
          ρ * ζ i := mul_le_mul hr hz hz0 hρ0
      linarith
    have mono2 : (2 + 4 * |α| + 4 * |β|) * (|w i * colA x j i| + |linW (colA x j) w / n|) ≤
        (2 + 4 * |α| + 4 * |β|) * (ζ i + μ) :=
      mul_le_mul_of_nonneg_left (add_le_add hz hm) hC2
    have rA : refA ν x J s w i l = w i * colA x j i + α * (w i * colA x j i) ^ 2 := rfl
    have rB : refB ν x J s w i l = β * (w i * colA x j i) ^ 2 := rfl
  · rw [eA, eB, rA, rB]
    exact ⟨p3.trans mono2, p4.trans mono2, p5.trans mono2, p6.trans mono2⟩
  · rw [eA, eB, rA, rB]
    exact ⟨p1.trans mono1, p2.trans mono1⟩

/-- Row majorant of the reference coefficients of a block. -/
def ζB (B : ℝ) (x : Rows n p) (J : Finset (Fin p)) (i : Fin n) : ℝ := B * ∑ j ∈ J, |colA x j i|

/-- Centring size of a block. -/
def μJ (x : Rows n p) (w : Vec n) (J : Finset (Fin p)) : ℝ := ∑ j ∈ J, |linW (colA x j) w / n|

/-- Normalization size of a block. -/
def ρJ (x : Rows n p) (w : Vec n) (J : Finset (Fin p)) : ℝ :=
  ∑ j ∈ J, 2 * (|quadQ (colA x j) w| + linW (colA x j) w ^ 2 / n)

/-- Constants of the block linearization. -/
def linC1 (ν : ProbabilityMeasure ℝ) (s : ℝ) : ℝ :=
  1 + 3 * |-(s * m3c ν) / 2| + 3 * |-(σc ν * s) / 2|
def linC2 (ν : ProbabilityMeasure ℝ) (s : ℝ) : ℝ :=
  2 + 4 * |-(s * m3c ν) / 2| + 4 * |-(σc ν * s) / 2|

/-- Deterministic coefficients of `ρJ` and `μJ`. -/
def linAJ (ν : ProbabilityMeasure ℝ) (s B : ℝ) (x : Rows n p) (J : Finset (Fin p)) (μb : ℝ) : ℝ :=
  3 * linC1 ν s * linC2 ν s ^ 2 * ∑ i, ζB B x J i * (ζB B x J i + μb) ^ 2
def linBJ (ν : ProbabilityMeasure ℝ) (s B : ℝ) (x : Rows n p) (J : Finset (Fin p)) (μb : ℝ) : ℝ :=
  6 * linC1 ν s * linC2 ν s ^ 2 * ∑ i, (ζB B x J i + μb) ^ 2

theorem ρJ_nonneg (x : Rows n p) (w : Vec n) (J : Finset (Fin p)) : 0 ≤ ρJ x w J :=
  sum_nonneg fun _ _ => by positivity

theorem μJ_nonneg (x : Rows n p) (w : Vec n) (J : Finset (Fin p)) : 0 ≤ μJ x w J :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- **Block linearization, linear in the random sizes.** On weights with `|wᵢ| ≤ B` and
`μJ ≤ μb`, `ζB + μb ≤ 1`, the error is `(Σ|κ|)(Σ|D3|)(A_J ρJ + B_J μJ)`. -/
theorem cubLin_lin2 (ν : ProbabilityMeasure ℝ) (x : Rows n p) (w : Vec n) (s B : ℝ)
    (J : Finset (Fin p)) (κ' : Fin 4 → ℝ) (D3 : (Fin 3 → Fin J.card) → ℝ) (hn : 0 < n)
    (hD : ∀ j ∈ J, 0 < ∑ k, dev x k j ^ 2)
    (hgood : ∀ j ∈ J, |quadQ (colA x j) w| + linW (colA x j) w ^ 2 / n ≤ 1 / 2)
    (hw : ∀ i, |w i| ≤ B) {μb : ℝ} (hμb : μJ x w J ≤ μb) (h1 : ∀ i, ζB B x J i + μb ≤ 1) :
    |cubLin (gvA ν (liftA (resample x w) (enumJ J)) (liftR (resample x w) (enumJ J) s))
          (gvB ν (liftR (resample x w) (enumJ J) s)) κ' D3 -
        cubLin (refA ν x J s w) (refB ν x J s w) κ' D3| ≤
      (∑ e : Fin 4, |κ' e|) * (∑ ι, |D3 ι|) *
        (linAJ ν s B x J μb * ρJ x w J + linBJ ν s B x J μb * μJ x w J) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hw ⟨0, hn⟩)
  have hζ0 : ∀ i, 0 ≤ ζB B x J i := fun i => mul_nonneg hB (sum_nonneg fun _ _ => abs_nonneg _)
  have hμ0 := μJ_nonneg x w J
  have hρ0 := ρJ_nonneg x w J
  have h := cubLin_lin ν x w s J κ' D3 hn hD hgood (ζB B x J) (μ := μJ x w J) (ρ := ρJ x w J)
    (fun i j hj => by
      rw [abs_mul]
      exact mul_le_mul (hw i) (single_le_sum (f := fun j => |colA x j i|)
        (fun _ _ => abs_nonneg _) hj) (abs_nonneg _) hB)
    (fun j hj => single_le_sum (f := fun j => |linW (colA x j) w / n|)
        (fun _ _ => abs_nonneg _) hj)
    (fun j hj => single_le_sum (f := fun j => 2 * (|quadQ (colA x j) w| +
        linW (colA x j) w ^ 2 / n)) (fun _ _ => by positivity) hj)
    (fun i => (add_le_add_left hμb _).trans (h1 i)) hρ0
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun _ _ => abs_nonneg _)))
  have hC1 : 0 ≤ linC1 ν s := by unfold linC1; positivity
  have hC2 : 0 ≤ linC2 ν s := by unfold linC2; positivity
  have hR : linAJ ν s B x J μb * ρJ x w J + linBJ ν s B x J μb * μJ x w J =
      ∑ i, (3 * linC1 ν s * linC2 ν s ^ 2 * (ζB B x J i * (ζB B x J i + μb) ^ 2) * ρJ x w J +
        6 * linC1 ν s * linC2 ν s ^ 2 * (ζB B x J i + μb) ^ 2 * μJ x w J) := by
    simp only [linAJ, linBJ, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [hR]
  refine sum_le_sum fun i _ => ?_
  have hz := hζ0 i
  have hsq : (ζB B x J i + μJ x w J) ^ 2 ≤ (ζB B x J i + μb) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e1 : (2 + 4 * |-(s * m3c ν) / 2| + 4 * |-(σc ν * s) / 2|) = linC2 ν s := rfl
  have e2 : (1 + 3 * |-(s * m3c ν) / 2| + 3 * |-(σc ν * s) / 2|) = linC1 ν s := rfl
  rw [e1, e2, mul_pow]
  have hA : 0 ≤ 3 * (linC1 ν s * (ρJ x w J * ζB B x J i + 2 * μJ x w J)) * linC2 ν s ^ 2 := by
    positivity
  calc 3 * (linC1 ν s * (ρJ x w J * ζB B x J i + 2 * μJ x w J)) *
        (linC2 ν s ^ 2 * (ζB B x J i + μJ x w J) ^ 2)
      = 3 * (linC1 ν s * (ρJ x w J * ζB B x J i + 2 * μJ x w J)) * linC2 ν s ^ 2 *
          (ζB B x J i + μJ x w J) ^ 2 := by ring
    _ ≤ 3 * (linC1 ν s * (ρJ x w J * ζB B x J i + 2 * μJ x w J)) * linC2 ν s ^ 2 *
          (ζB B x J i + μb) ^ 2 := mul_le_mul_of_nonneg_left hsq hA
    _ = _ := by ring

end Section811
end OrdinaryWildThreeHalves
