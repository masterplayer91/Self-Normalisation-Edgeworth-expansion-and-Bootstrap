/-
  Goodness of row-quadratic widths with bounded weights, and the deletion width of the kept set
  `kfSel c₀ c₁ x (resample x w)`.
-/
import SelfNormalized.Section814RQMean

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- Functions bounded on the weight support are integrable. -/
theorem integrable_of_supp {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hC : ∀ y, |y| ≤ B → |f y| ≤ C) :
    Integrable f (ν : Measure ℝ) := by
  refine (integrable_const C).mono' hm.aestronglyMeasurable ?_
  filter_upwards [weights.2.2] with y hy
  simpa [Real.norm_eq_abs] using hC y hy

theorem integrable_of_cont {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (ν : Measure ℝ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hf.continuousOn
  exact integrable_of_supp weights hf.measurable fun y hy => by
    simpa [Real.norm_eq_abs] using hC y (abs_le.mp hy)

/-- A width with measurable, support-bounded rows is good. -/
theorem RQ.good_of_bdd {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (F : RQ n)
    (hψm : ∀ i, Measurable (F.ψ i)) (hφm : ∀ k i, Measurable (F.φ k i))
    (hψ0 : ∀ i y, 0 ≤ F.ψ i y)
    (hψb : ∀ i, ∃ C, ∀ y, |y| ≤ B → |F.ψ i y| ≤ C)
    (hφb : ∀ k i, ∃ C, ∀ y, |y| ≤ B → |F.φ k i y| ≤ C) : F.Good ν where
  ψm := hψm
  φm := hφm
  ψ0 := hψ0
  ψi i := by obtain ⟨C, hC⟩ := hψb i; exact integrable_of_supp weights (hψm i) hC
  φi k i := by obtain ⟨C, hC⟩ := hφb k i; exact integrable_of_supp weights (hφm k i) hC
  φ2 k i := by
    obtain ⟨C, hC⟩ := hφb k i
    refine integrable_of_supp weights ((hφm k i).pow_const 2) (C := C ^ 2) fun y hy => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC y hy) 2

theorem RQ.good_of_cont {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (F : RQ n)
    (hψc : ∀ i, Continuous (F.ψ i)) (hφc : ∀ k i, Continuous (F.φ k i))
    (hψ0 : ∀ i y, 0 ≤ F.ψ i y) : F.Good ν :=
  RQ.good_of_bdd weights F (fun i => (hψc i).measurable) (fun k i => (hφc k i).measurable) hψ0
    (fun i => by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
        (hψc i).continuousOn
      exact ⟨C, fun y hy => by simpa [Real.norm_eq_abs] using hC y (abs_le.mp hy)⟩)
    (fun k i => by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
        (hφc k i).continuousOn
      exact ⟨C, fun y hy => by simpa [Real.norm_eq_abs] using hC y (abs_le.mp hy)⟩)

/-! ### Deletion width of a column -/

/-- The cutoffs of `omittedColumn c`. -/
def cut0 (n p : ℕ) (c : ℝ) : ℝ := c * √(n : ℝ) / (truncOrder (rate n p) * logSize n p)
def cut1 (n p : ℕ) (c : ℝ) : ℝ := c * √(n : ℝ) / (truncOrder (rate n p) * √(logSize n p))
def cut2 (n p : ℕ) (c : ℝ) : ℝ := c * √(n : ℝ) / √(logSize n p)
def cutH (n p : ℕ) : ℝ := 1 / (truncOrder (rate n p) * logSize n p)

/-- Row-quadratic width of the event that column `d` of the resample is omitted. -/
def delRQ (x : Rows n p) (c : ℝ) (d : Fin p) : RQ n :=
  RQ.mk' (fun i y => hit (cut2 n p c) (y * dev x i d) +
      middle n (cut0 n p c) (cut1 n p c) (y * dev x i d) / cutH n p)
    (fun (_ : Unit) i y => hit (cut1 n p c) (y * dev x i d) / 2)

open scoped Classical in
theorem omitted_resample_le (x : Rows n p) (c : ℝ) (d : Fin p) (w : Vec n)
    (hh : 0 < cutH n p) :
    (if resample x w ∈ omittedColumn c d then (1 : ℝ) else 0) ≤ (delRQ x c d).eval w := by
  classical
  have h := omitted_ind_le (fun i => resample x w i d) (t₀ := cut0 n p c) (t₁ := cut1 n p c)
    (t₂ := cut2 n p c) hh
  unfold delRQ RQ.eval RQ.mk' rqFull
  simp only [Fintype.univ_punit, sum_singleton]
  have e : ∀ i, resample x w i d = w i * dev x i d := fun i => rfl
  simp only [e] at h
  convert h using 2

open scoped Classical in
/-- Deletion indicator of the kept set `kfSel`: resample omission plus data marking. -/
theorem kf_del_le (x : Rows n p) (c₀ c₁ : ℝ) (d : Fin p) (w : Vec n) (hh : 0 < cutH n p) :
    (if d ∉ kfSel c₀ c₁ x (resample x w) then (1 : ℝ) else 0) ≤
      (delRQ x c₀ d).eval w + (if x ∈ omittedColumn c₁ d then 1 else 0) := by
  have h1 := omitted_resample_le x c₀ d w hh
  have key : d ∉ kfSel c₀ c₁ x (resample x w) →
      resample x w ∈ omittedColumn c₀ d ∨ x ∈ omittedColumn c₁ d := by
    intro hd
    by_contra hc
    push_neg at hc
    apply hd
    unfold kfSel unmarkedSel
    rw [Finset.mem_inter, mem_keep, Finset.mem_filter]
    exact ⟨hc.1, Finset.mem_univ _, hc.2⟩
  have hR0 : 0 ≤ (delRQ x c₀ d).eval w :=
    le_trans (by split_ifs <;> norm_num) h1
  by_cases hd : d ∉ kfSel c₀ c₁ x (resample x w)
  · rw [if_pos hd]
    rcases key hd with hk | hm
    · rw [if_pos hk] at h1
      have : 0 ≤ (if x ∈ omittedColumn c₁ d then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    · rw [if_pos hm]; linarith
  · rw [if_neg hd]
    have : 0 ≤ (if x ∈ omittedColumn c₁ d then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    linarith

end Section811
end OrdinaryWildThreeHalves
