/-
  GAP 6, part 7: deterministic (data-level) majorants on good weights.
  * `gv_entry_le`: the block lift coefficients are at most `C₂ (ζB + μb)`.
  * `cubMass_le_det`, `highRem_le_det`: the cubic mass and the higher-order block majorant.
  * `refCub_abs_le`, `delSieve_le_ind`: deleted blocks of the reference row sums are charged to
    deletion indicators with deterministic column weights.
-/
import SelfNormalized.Section814EdgeRem

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- Good-weight conditions on a block. -/
def BlockGood (x : Rows n p) (w : Vec n) (B : ℝ) (J : Finset (Fin p)) (μb : ℝ) : Prop :=
  (∀ i, |w i| ≤ B) ∧ (∀ j ∈ J, 0 < ∑ k, dev x k j ^ 2) ∧
    (∀ j ∈ J, |quadQ (colA x j) w| + linW (colA x j) w ^ 2 / n ≤ 1 / 2) ∧
    μJ x w J ≤ μb ∧ ∀ i, ζB B x J i + μb ≤ 1

theorem gv_entry_le (ν : ProbabilityMeasure ℝ) (x : Rows n p) (w : Vec n) (s B : ℝ)
    (J : Finset (Fin p)) {μb : ℝ} (hn : 0 < n) (hG : BlockGood x w B J μb) (i : Fin n)
    (l : Fin J.card) :
    |gvA ν (liftA (resample x w) (enumJ J)) (liftR (resample x w) (enumJ J) s) i l| ≤
        linC2 ν s * (ζB B x J i + μb) ∧
      |gvB ν (liftR (resample x w) (enumJ J) s) i l| ≤ linC2 ν s * (ζB B x J i + μb) := by
  obtain ⟨hw, hD, hgood, hμb, h1⟩ := hG
  have hB : 0 ≤ B := (abs_nonneg _).trans (hw ⟨0, hn⟩)
  have hj : enumJ J l ∈ J := Finset.orderEmbOfFin_mem J rfl l
  set j := enumJ J l
  have hg := hgood j hj
  have hL0 : 0 ≤ linW (colA x j) w ^ 2 / n := by positivity
  have hv : 0 < vRes x w j := by
    unfold vRes; linarith [neg_abs_le (quadQ (colA x j) w)]
  obtain ⟨eA, eB⟩ := lift_resample_eq ν x w s (enumJ J) l i hn (hD j hj) hv
  have hrb := ratio_bounds hg hL0
  have hvr : vRes x w j = 1 + quadQ (colA x j) w - linW (colA x j) w ^ 2 / n := rfl
  rw [← hvr] at hrb
  have hz : |w i * colA x j i| ≤ ζB B x J i := by
    unfold ζB; rw [abs_mul]
    exact mul_le_mul (hw i) (single_le_sum (f := fun j => |colA x j i|)
      (fun _ _ => abs_nonneg _) hj) (abs_nonneg _) hB
  have hm : |linW (colA x j) w / n| ≤ μb :=
    (single_le_sum (f := fun j => |linW (colA x j) w / n|) (fun _ _ => abs_nonneg _) hj).trans hμb
  have hzm : |w i * colA x j i| + |linW (colA x j) w / n| ≤ 1 :=
    (add_le_add hz hm).trans (h1 i)
  obtain ⟨-, -, p3, p4, -, -⟩ := entry_pert (α := -(s * m3c ν) / 2) (β := -(σc ν * s) / 2)
    hrb.1 hrb.2 hzm
  have hC2 : 0 ≤ linC2 ν s := by unfold linC2; positivity
  have mono : linC2 ν s * (|w i * colA x j i| + |linW (colA x j) w / n|) ≤
      linC2 ν s * (ζB B x J i + μb) := mul_le_mul_of_nonneg_left (add_le_add hz hm) hC2
  rw [eA, eB]
  exact ⟨p3.trans mono, p4.trans mono⟩

/-- Deterministic cubic mass of a block. -/
def cubMaj (ν : ProbabilityMeasure ℝ) (s B : ℝ) (x : Rows n p) (J : Finset (Fin p)) (μb : ℝ) : ℝ :=
  (∑ e : Fin 4, |edgeκ ν e|) * ∑ i, (2 * J.card * (linC2 ν s * (ζB B x J i + μb))) ^ 3

theorem cubMass_le_det (ν : ProbabilityMeasure ℝ) (x : Rows n p) (w : Vec n) (s B : ℝ)
    (J : Finset (Fin p)) {μb : ℝ} (hn : 0 < n) (hG : BlockGood x w B J μb) :
    cubMass (gvA ν (liftA (resample x w) (enumJ J)) (liftR (resample x w) (enumJ J) s))
      (gvB ν (liftR (resample x w) (enumJ J) s)) (edgeκ ν) ≤ cubMaj ν s B x J μb := by
  unfold cubMass cubMaj
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_)
    (sum_nonneg fun _ _ => abs_nonneg _)
  refine pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) ?_ 3
  calc ∑ l, (|gvA ν (liftA (resample x w) (enumJ J)) (liftR (resample x w) (enumJ J) s) i l| +
        |gvB ν (liftR (resample x w) (enumJ J) s) i l|)
      ≤ ∑ _l : Fin J.card, (linC2 ν s * (ζB B x J i + μb) + linC2 ν s * (ζB B x J i + μb)) :=
        sum_le_sum fun l _ => add_le_add (gv_entry_le ν x w s B J hn hG i l).1
          (gv_entry_le ν x w s B J hn hG i l).2
    _ = 2 * J.card * (linC2 ν s * (ζB B x J i + μb)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Deterministic higher-order block majorant. -/
def highMaj (ν : ProbabilityMeasure ℝ) (Cb s B : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (x : Rows n p)
    (μb : Finset (Fin p) → ℝ) (J : Finset (Fin p)) : ℝ :=
  Cb ^ J.card * cubMaj ν s B x J (μb J) ^ 2 * logW (blockG A J s) ^ 3 * blockG A J s

theorem highRem_le_det (ν : ProbabilityMeasure ℝ) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (A : Matrix (Fin p) (Fin p) ℝ) (x : Rows n p) (w : Vec n) (s B : ℝ) (J : Finset (Fin p))
    (μb : Finset (Fin p) → ℝ) (hn : 0 < n) (hG : BlockGood x w B J (μb J)) :
    highRem ν Cb A (resample x w) s J ≤ highMaj ν Cb s B A x μb J := by
  unfold highRem highMaj
  have h := cubMass_le_det ν x w s B J hn hG
  have h0 := cubMass_nonneg (gvA ν (liftA (resample x w) (enumJ J)) (liftR (resample x w) (enumJ J) s))
    (gvB ν (liftR (resample x w) (enumJ J) s)) (edgeκ ν)
  have hW : 0 ≤ logW (blockG A J s) := by linarith [logW_ge_one A J s]
  have hGg := blockG_nonneg A J s
  have hC := pow_nonneg hCb J.card
  have h2 := pow_le_pow_left₀ h0 h 2
  have hW3 := pow_nonneg hW 3
  have := mul_le_mul_of_nonneg_left h2 hC
  have := mul_le_mul_of_nonneg_right this hW3
  exact mul_le_mul_of_nonneg_right this hGg

/-- Deterministic size of a reference block row sum. -/
def refMaj (ν : ProbabilityMeasure ℝ) (s B : ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) : ℝ :=
  (∑ e : Fin 4, |edgeκ ν e|) * (∑ ι, |D3 J ι|) * ∑ i, 3 * (linC2 ν s * ζB B x J i) ^ 3

theorem refCub_abs_le (ν : ProbabilityMeasure ℝ) (s B : ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (w : Vec n) (J : Finset (Fin p))
    (hw : ∀ i, |w i| ≤ B) (hB : 0 ≤ B) (h1 : ∀ i, ζB B x J i ≤ 1) :
    |refCub ν s x D3 w J| ≤ refMaj ν s B x D3 J := by
  unfold refCub refMaj
  refine cubLin_abs_le _ _ _ _ (fun i => linC2 ν s * ζB B x J i) fun i l => ?_
  have hj : enumJ J l ∈ J := Finset.orderEmbOfFin_mem J rfl l
  set z := w i * colA x (enumJ J l) i
  have hz : |z| ≤ ζB B x J i := by
    unfold ζB; simp only [z]; rw [abs_mul]
    exact mul_le_mul (hw i) (single_le_sum (f := fun j => |colA x j i|)
      (fun _ _ => abs_nonneg _) hj) (abs_nonneg _) hB
  have hzm : |z| + |(0 : ℝ)| ≤ 1 := by rw [abs_zero, add_zero]; exact hz.trans (h1 i)
  obtain ⟨-, -, -, -, p5, p6⟩ := entry_pert (r := 1) (ρ := 0) (α := -(s * m3c ν) / 2)
    (β := -(σc ν * s) / 2) (by norm_num) (by norm_num) hzm
  have hC2 : 0 ≤ linC2 ν s := by unfold linC2; positivity
  rw [abs_zero, add_zero] at p5 p6
  have mono : linC2 ν s * |z| ≤ linC2 ν s * ζB B x J i := mul_le_mul_of_nonneg_left hz hC2
  exact ⟨p5.trans mono, p6.trans mono⟩

/-- Deletion weight of a column. -/
def delWeight (T : Finset (Fin p)) (k : ℕ) (C : Finset (Fin p) → ℝ) (d : Fin p) : ℝ :=
  ∑ r ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard r,
    if J ⊆ T ∧ d ∈ J then C J else 0

/-- **Deleted blocks charged to deleted columns.** -/
theorem delSieve_le_ind (S T : Finset (Fin p)) (k : ℕ) (C M : Finset (Fin p) → ℝ)
    (hCM : ∀ J, J ⊆ T → J.card ≤ k + 1 → |C J| ≤ M J) :
    delSieve S T C k ≤ ∑ d ∈ T, (if d ∉ S then 1 else 0) * delWeight T k M d := by
  unfold delSieve delWeight
  have step : ∀ r ∈ range (k + 2), ∀ J ∈ (univ : Finset (Fin p)).powersetCard r,
      (∑ d ∈ T, if d ∉ S ∧ J ⊆ T ∧ d ∈ J then |C J| else 0) ≤
        ∑ d ∈ T, (if d ∉ S then 1 else 0) * (if J ⊆ T ∧ d ∈ J then M J else 0) :=
    fun r hr J hJ => sum_le_sum fun d _ => by
      have hc : J.card ≤ k + 1 := by
        rw [mem_powersetCard] at hJ; rw [hJ.2]; rw [Finset.mem_range] at hr; omega
      by_cases h : d ∉ S ∧ J ⊆ T ∧ d ∈ J
      · rw [if_pos h, if_pos h.1, if_pos h.2, one_mul]; exact hCM J h.2.1 hc
      · rw [if_neg h]
        split_ifs <;> simp_all
  refine (sum_le_sum fun r hr => sum_le_sum (step r hr)).trans (le_of_eq ?_)
  simp only [Finset.mul_sum]
  calc _ = ∑ r ∈ range (k + 2), ∑ d ∈ T, ∑ J ∈ (univ : Finset (Fin p)).powersetCard r,
        (if d ∉ S then 1 else 0) * (if J ⊆ T ∧ d ∈ J then M J else 0) :=
        sum_congr rfl fun r _ => sum_comm
    _ = _ := sum_comm

end Section811
end OrdinaryWildThreeHalves
