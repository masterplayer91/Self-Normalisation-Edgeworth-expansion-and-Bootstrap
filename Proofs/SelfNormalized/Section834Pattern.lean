import SelfNormalized.Section834Final
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000
variable [NeZero p] {s f u e T h : ℝ} {ν : ProbabilityMeasure ℝ}
variable {x : Rows n p} {N : (Fin n → ℝ) → ℝ}

omit [NeZero p] in
theorem strict_margin {a t y q z P : ℝ} (qp : 0 < q) (ap : 0 < a) (tn : |t| ≤ a)
    (b : a^2*(q-1)^2+P^2 < a*z) :
    (t+z ≤ y-t/2*(q-1)+P → t < y/√q+P) ∧
    (t < y/√q+P → t-z ≤ y-t/2*(q-1)+P) := by
  have j := abs_lt.mp (lt_of_mul_lt_mul_left ((tangent_error qp.le tn ap.le).trans_lt b) ap.le)
  have eq : t < y/√q+P ↔ (t-P)*√q < y := by
    rw [←sub_lt_iff_lt_add,lt_div_iff₀ (sqrt_pos.mpr qp)]
  rw [eq]
  constructor <;> intro k <;> linarith only [k,j.1,j.2]

def squares (x : Rows n p) (w : Fin n → ℝ) (j : Fin p) :=
  ∑ i, (draw x w i j)^2 / (n:ℝ)

def lines (x : Rows n p) (w : Fin n → ℝ) (j : Fin p) :=
  (∑ i, draw x w i j) / √(n:ℝ)

omit [NeZero p] in
theorem ratio_eq [NeZero n] (x : Rows n p) (w : Fin n → ℝ) (j : Fin p) :
    component (draw x w) j = lines x w j / √(squares x w j) := by
  have np : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn : (√(n:ℝ)) ≠ 0 := by positivity
  unfold lines squares component columnNorm
  rw [← sum_div,Real.sqrt_div (sum_nonneg (fun i _ => sq_nonneg _)),div_div_div_cancel_right₀ hn]

def pattern (x : Rows n p) (P : (Fin n → ℝ) → ℝ) (t : ℝ)
    (I : Finset (Fin p)) (z : Fin p → ℝ) (w : Fin n → ℝ) :=
  I.filter fun j => t+z j ≤ lines x w j-t/2*(squares x w j-1)+P w

theorem missing_iff (x : Rows n p) (P : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) (t : ℝ) :
    maximum .upper (draw x w)+P w ≤ t ↔ ∀ j, component (draw x w) j + P w ≤ t := by
  simp only [←le_sub_iff_add_le,maximum,Finset.sup'_le_iff,coordScore,mem_univ,true_implies]

/-- A single simultaneous exception for denominators and displacements.
The discarded columns are charged only for actual ratio exceedances. -/
structure Trial (ν : ProbabilityMeasure ℝ) (x : Rows n p) (P : (Fin n → ℝ) → ℝ)
    (t v e : ℝ) where
  I : Finset (Fin p)
  z : Fin p → ℝ
  E : Set (Fin n → ℝ)
  a : ℝ
  ap : 0 < a
  tn : |t| ≤ a
  l : ℝ
  low : ∀ w ∉ E, l + P w ≤ t
  pos : ∀ w ∉ E, ∀ j ∈ I, 0 < squares x w j
  margin : ∀ w ∉ E, ∀ j ∈ I, a^2*(squares x w j-1)^2+(P w)^2 < a*z j
  loss : Fin p → ℝ
  tail : ∀ j ∈ Iᶜ, (sample ν n).real {w | l < component (draw x w) j} ≤ loss j
  b : ℝ
  price : (sample ν n).real E + ∑ j ∈ Iᶜ, loss j ≤ b
  small : Cells (sample ν n) (pattern x P t I (-z)) v (e-b)
  large : Cells (sample ν n) (pattern x P t I z) v (e-b)

variable [NeZero n] {P : (Fin n → ℝ) → ℝ} {t v : ℝ}

def Trial.sides (r : Trial ν x P t v e) :
    Sides (p:=p) (sample ν n) {w | maximum .upper (draw x w) + P w ≤ t} v e := by
  let A := fun j => {w | r.l < component (draw x w) j}
  have hh (w) (hw : w ∉ r.E) (j) (hj : j ∈ r.I) :=
    strict_margin (y:=lines x w j) (r.pos w hw j hj) r.ap r.tn (r.margin w hw j hj)
  refine ⟨_,_, r.E ∪ (⋃ j ∈ r.Iᶜ, A j), ?_, ?_, r.b, ?_, r.small, r.large⟩
  · intro w hw
    by_cases bad : w ∈ r.E
    · exact Or.inr (Or.inl bad)
    by_cases big : w ∈ ⋃ j ∈ r.Iᶜ, A j
    · exact Or.inr (Or.inr big)
    left
    apply (missing_iff x P w t).mpr
    intro j
    by_cases kept : j ∈ r.I
    · rw [ratio_eq]
      apply le_of_not_gt
      intro h
      have q := (hh w bad j kept).2 h
      have key : j ∈ pattern x P t r.I (-r.z) w :=
        mem_filter.mpr ⟨kept,by simpa only [Pi.neg_apply,sub_eq_add_neg] using q⟩
      change pattern x P t r.I (-r.z) w = ∅ at hw
      rw [hw] at key
      simp at key
    · have y : component (draw x w) j ≤ r.l := le_of_not_gt fun lt =>
        big (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨mem_compl.mpr kept,lt⟩⟩)
      exact (add_le_add y le_rfl).trans (r.low w bad)
  · intro w hw
    by_cases bad : w ∈ r.E
    · exact Or.inr (Or.inl bad)
    left
    apply filter_eq_empty_iff.mpr
    intro j hj lt
    have y := (missing_iff x P w t).mp hw j
    rw [ratio_eq] at y
    exact (not_lt.mpr y) ((hh w bad j hj).1 lt)
  · refine (measureReal_union_le ..).trans (le_trans (add_le_add le_rfl ?_) r.price)
    exact (measureReal_biUnion_finset_le (μ:=sample ν n) r.Iᶜ A).trans (sum_le_sum r.tail)

#print axioms Trial.sides
end OrdinaryWildThreeHalves.Calibration.Endpoints
