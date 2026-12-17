/-
  The inner correction at the parent itself (`w = 1`) against the centre `h₀`.
-/
import SelfNormalized.Section815H0Fluct
import SelfNormalized.Section814BlockShift

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section813

variable {n m : ℕ}

theorem liftX_eq_movedX (x : Rows n (m + 1)) (t : ℝ) (j l : Fin (m + 1)) :
    Section811.liftX x t j l = Section811.movedX x t 0 j l := by
  unfold Section811.liftX Section811.movedX; simp

theorem liftY_eq_movedY (x : Rows n (m + 1)) (t : ℝ) (j l : Fin (m + 1)) :
    Section811.liftY x t j l = Section811.movedY x t 0 j l := by
  unfold Section811.liftY Section811.movedY; simp

theorem movedCJ_zero (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (t : ℝ) :
    Section811.movedCJ ν x t 0 0 = Section811.edgeCJ ν x t := by
  funext J
  unfold Section811.movedCJ Section811.edgeCJ Section811.movedA Section811.movedR
  simp

/-- Covariance part at the parent minus `w3H0`. -/
theorem covPart_one (ν : ProbabilityMeasure ℝ) (hm3 : (∫ w, w ^ 3 ∂(ν : Measure ℝ)) = 1)
    (x : Rows n (m + 1)) (t : ℝ) (A H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Reg : Finset (Fin (m + 1))) :
    (∑ j, ∑ l, Section811.liftDelta ν x A t j l * H j l) / 2 -
      Section811.w3H0 ν x (fun j l => ∑ a, A j a * A l a) H (Section811.covKX ν x t Reg)
        (Section811.covKY ν x t Reg) =
      (∑ j, ∑ l, H j l * ((if j ∈ Reg ∧ l ∈ Reg then 0 else -t / 2 *
        (∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 +
          ∑ i, Section811.colA x l i * Section811.colA x j i ^ 2)) +
        ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) *
          (Section811.movedY x t 0 j l - Section811.covKY ν x t Reg j l))) / 2 := by
  unfold Section811.w3H0
  rw [← sub_div]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hX := movedX_sub_covKX ν hm3 x t 0 Reg j l
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hX
  have hD : Section811.liftDelta ν x A t j l = Section811.rho0 x j l +
      Section811.movedX x t 0 j l + ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * Section811.movedY x t 0 j l -
      ∑ a, A j a * A l a := by
    unfold Section811.liftDelta
    rw [Section811.liftCovG_split, Section811.liftA_prod_rho0, liftX_eq_movedX, liftY_eq_movedY, hm3]
    ring
  rw [hD, hm3, ← hX]
  ring

/-- Crude width of the covariance part at the parent. -/
def covOneW (m4 t : ℝ) (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Reg : Finset (Fin (m + 1)))
    (x : Rows n (m + 1)) : ℝ :=
  (∑ j, ∑ l, |H j l| * ((if j ∈ Reg ∧ l ∈ Reg then 0 else |t|) +
    |m4 - 1| * (t ^ 2 / 4 * (1 + m4) * P4 x j l + t ^ 2 / 8 * (P4 x j j + P4 x l l)))) / 2

/-- **The inner correction at the parent against `g · h₀`.** -/
theorem innerCdG_one (ν : ProbabilityMeasure ℝ) (hm3 : (∫ w, w ^ 3 ∂(ν : Measure ℝ)) = 1)
    (hm4 : 0 ≤ ∫ w, w ^ 4 ∂(ν : Measure ℝ)) (d : ℕ)
    (x : Rows n (m + 1)) (c : Rows n (m + 1) → Finset (Fin (m + 1))) (lam : ℝ) (k : ℕ)
    (A B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ) (Reg : Finset (Fin (m + 1))) (κE Eh Hh : ℝ)
    (hedge : |Section811.corrSum (c x) (Section811.edgeCJ ν x t) k - κE| ≤ Eh)
    (hhigh : |Section811.corrSum (c x) (Section811.highCJ ν d x t) k| ≤ Hh) :
    |Section811.innerCdG ν d x c lam k B₀ (Section811.liftDelta ν x A) t -
        (Section811.w3H0 ν x (fun j l => ∑ a, A j a * A l a)
          (Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀)
          (Section811.covKX ν x t Reg) (Section811.covKY ν x t Reg) + κE)| ≤
      covOneW (∫ w, w ^ 4 ∂(ν : Measure ℝ)) t
        (Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀) Reg x + Eh + Hh := by
  set H := Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀
  unfold Section811.innerCdG
  have hsplit : Section811.corrSum (c x) (Section811.edgeCJd ν d x t) k =
      Section811.corrSum (c x) (Section811.edgeCJ ν x t) k +
        Section811.corrSum (c x) (Section811.highCJ ν d x t) k := by
    unfold Section811.edgeCJd; exact Section811.corrSum_add _ _ _ _
  rw [hsplit]
  have hc := covPart_one ν hm3 x t A H Reg
  set W := (∑ j, ∑ l, Section811.liftDelta ν x A t j l * H j l) / 2
  set w0 := Section811.w3H0 ν x (fun j l => ∑ a, A j a * A l a) H (Section811.covKX ν x t Reg)
    (Section811.covKY ν x t Reg)
  have hcov : |W - w0| ≤ covOneW (∫ w, w ^ 4 ∂(ν : Measure ℝ)) t H Reg x := by
    rw [hc]
    unfold covOneW
    rw [abs_div, abs_two]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · split_ifs
      · simp
      · rw [abs_mul, abs_div, abs_neg, abs_two]
        have := (abs_add _ _).trans (add_le_add (colA_cube_abs_le x j l) (colA_cube_abs_le x l j))
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ |t| / 2)
        linarith
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := movedY_sub_covKY_le ν x t 0 Reg j l hm4
      simpa using this
  have e : W + (Section811.corrSum (c x) (Section811.edgeCJ ν x t) k +
      Section811.corrSum (c x) (Section811.highCJ ν d x t) k) - (w0 + κE) =
      (W - w0) + (Section811.corrSum (c x) (Section811.edgeCJ ν x t) k - κE) +
        Section811.corrSum (c x) (Section811.highCJ ν d x t) k := by ring
  rw [e]
  exact (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add hcov hedge)) hhigh)

/-- **Threshold regularity of the centre through the inner correction.** -/
theorem centre_lip {Cb Ca gb ga hb ha tb ta Ub Ua Ls Kg gmin Cmax : ℝ} (hgm : 0 < gmin)
    (hgb : gmin ≤ gb) (hga : gmin ≤ ga)
    (hb' : |Cb - gb * hb| ≤ Ub) (ha' : |Ca - ga * ha| ≤ Ua)
    (hC : |Cb - Ca| ≤ Ls * |tb - ta|) (hg : |gb - ga| ≤ Kg * |tb - ta|) (hCa : |Ca| ≤ Cmax) :
    |hb - ha| ≤ (Ls / gmin + Cmax * Kg / gmin ^ 2) * |tb - ta| + Ub / gmin + Ua / gmin := by
  have gb0 : 0 < gb := hgm.trans_le hgb
  have ga0 : 0 < ga := hgm.trans_le hga
  have e : hb - ha = -(Cb - gb * hb) / gb + (Cb - Ca) / gb + Ca * ((ga - gb) / (gb * ga)) +
      (Ca - ga * ha) / ga := by
    field_simp; ring
  rw [e]
  have hUb0 : 0 ≤ Ub := (abs_nonneg _).trans hb'
  have hUa0 : 0 ≤ Ua := (abs_nonneg _).trans ha'
  have hd := abs_nonneg (tb - ta)
  have k1 : |-(Cb - gb * hb) / gb| ≤ Ub / gmin := by
    rw [abs_div, abs_neg, abs_of_pos gb0]
    exact (div_le_div_of_nonneg_right hb' gb0.le).trans (div_le_div_of_nonneg_left hUb0 hgm hgb)
  have k4 : |(Ca - ga * ha) / ga| ≤ Ua / gmin := by
    rw [abs_div, abs_of_pos ga0]
    exact (div_le_div_of_nonneg_right ha' ga0.le).trans (div_le_div_of_nonneg_left hUa0 hgm hga)
  have hLs0 : 0 ≤ Ls * |tb - ta| := (abs_nonneg _).trans hC
  have k2 : |(Cb - Ca) / gb| ≤ Ls / gmin * |tb - ta| := by
    rw [abs_div, abs_of_pos gb0, div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hC gb0.le).trans (div_le_div_of_nonneg_left hLs0 hgm hgb)
  have hprod : gmin ^ 2 ≤ gb * ga := by rw [_root_.sq]; exact mul_le_mul hgb hga hgm.le gb0.le
  have k3 : |Ca * ((ga - gb) / (gb * ga))| ≤ Cmax * Kg / gmin ^ 2 * |tb - ta| := by
    rw [abs_mul, abs_div, abs_of_pos (mul_pos gb0 ga0), abs_sub_comm]
    have hK0 : 0 ≤ Kg * |tb - ta| := (abs_nonneg _).trans hg
    have hC0 : 0 ≤ Cmax := (abs_nonneg _).trans hCa
    calc |Ca| * (|gb - ga| / (gb * ga)) ≤ Cmax * (Kg * |tb - ta| / gmin ^ 2) := by
          refine mul_le_mul hCa ?_ (by positivity) hC0
          exact (div_le_div_of_nonneg_right hg (by positivity)).trans
            (div_le_div_of_nonneg_left hK0 (by positivity) hprod)
      _ = _ := by ring
  have := abs_add (-(Cb - gb * hb) / gb + (Cb - Ca) / gb + Ca * ((ga - gb) / (gb * ga))) ((Ca - ga * ha) / ga)
  have := abs_add (-(Cb - gb * hb) / gb + (Cb - Ca) / gb) (Ca * ((ga - gb) / (gb * ga)))
  have := abs_add (-(Cb - gb * hb) / gb) ((Cb - Ca) / gb)
  have : (Ls / gmin + Cmax * Kg / gmin ^ 2) * |tb - ta| = Ls / gmin * |tb - ta| +
    Cmax * Kg / gmin ^ 2 * |tb - ta| := by ring
  linarith

/-- **Outer W3 assembled with a slack in the centre regularity.** -/
theorem outer_w3_point2 {s a ta g f₀ Kq Lh hpop shpop δh : ℝ} (hg : 0 < g) (hf : 0 < f₀)
    (hLh : 0 ≤ Lh) (hKq : 0 ≤ Kq) (hδ : 0 ≤ δh)
    {H tβ hβ ha β sh e ℓ r q ε : ℝ}
    (hH : H = s - tβ + hβ) (hβa : β - a = -sh + e)
    (hQ : |tβ - ta - (β - a) / g| ≤ Kq * (β - a) ^ 2)
    (hL : |hβ - ha| ≤ Lh * |tβ - ta| + δh) (ht : |tβ - ta| ≤ |β - a| / f₀)
    (hh : |ha - hpop - ℓ| ≤ r) (hs : |sh - shpop| ≤ q) (he : |e| ≤ ε) :
    |H - (s - ta + hpop + shpop / g) - ℓ| ≤
      Kq * (4 * shpop ^ 2 + 4 * q ^ 2 + 2 * ε ^ 2) + ε / g +
        Lh * ((|shpop| + q + ε) / f₀) + r + q / g + δh := by
  set M := Lh * |tβ - ta|
  have hM : 0 ≤ M := mul_nonneg hLh (abs_nonneg _)
  set d := hβ - ha
  set cd := max (-M) (min M d)
  have hcd : |cd| ≤ M := by
    rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hrest : |d - cd| ≤ δh := by
    show |d - max (-M) (min M d)| ≤ δh
    have hL' : |d| ≤ M + δh := hL
    rw [abs_le] at hL' ⊢
    constructor
    · by_cases h1 : d ≤ M
      · rw [min_eq_right h1]
        by_cases h2 : -M ≤ d
        · rw [max_eq_right h2]; simp; linarith
        · push_neg at h2; rw [max_eq_left h2.le]; linarith
      · push_neg at h1
        rw [min_eq_left h1.le, max_eq_right (by linarith)]; linarith
    · by_cases h1 : d ≤ M
      · rw [min_eq_right h1]
        by_cases h2 : -M ≤ d
        · rw [max_eq_right h2]; simp; linarith
        · push_neg at h2; rw [max_eq_left h2.le]; linarith
      · push_neg at h1
        rw [min_eq_left h1.le, max_eq_right (by linarith)]; linarith
  have key := outer_w3_point (s := s) (a := a) (ta := ta) (shpop := shpop) (hpop := hpop) hg hf hLh hKq
    (H := s - tβ + (ha + cd)) (hβ := ha + cd) rfl hβa hQ (by simpa using hcd) ht hh hs he
  have e : H - (s - ta + hpop + shpop / g) - ℓ =
      (s - tβ + (ha + cd) - (s - ta + hpop + shpop / g) - ℓ) + (d - cd) := by
    rw [hH]; ring
  rw [e]
  exact (abs_add _ _).trans (add_le_add key hrest)

end Section813
end OrdinaryWildThreeHalves
