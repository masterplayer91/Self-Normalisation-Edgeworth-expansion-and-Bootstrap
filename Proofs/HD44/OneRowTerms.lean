import HD44.ScatterIndex
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

variable {a : Tensor ι n} {b : Base ι} {S : Finset (Fin n)} {r t : ι → ℝ}
  {u v : Vec n} {z : Pick n} {i : Fin n}

def val (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n)) (r : ι → ℝ)
    (j : Term ι n) := r j.1 * coef a b j * keep S j.2

def frozen (a : Tensor ι n) (b : Base ι) (t : ι → ℝ) :=
  ∑ j : Term ι n, if supp j.2 = ∅ then t j.1 * coef a b j else 0

def cross (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n)) (t : ι → ℝ)
    (j : Term ι n) (v : Vec n) :=
  if 2 ≤ (supp j.2).card then val a b S t j * mono j.2 v else 0

def oneRow (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n)) (t : ι → ℝ)
    (i : Fin n) (x : ℝ) :=
  ∑ j : Term ι n, if supp j.2 = {i} then val a b S t j * x ^ deg j.2 else 0

theorem split_term (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n))
    (t : ι → ℝ) (j : Term ι n) (v : Vec n) :
    val a b S t j * mono j.2 v =
      (if supp j.2 = ∅ then t j.1 * coef a b j else 0) +
      (∑ i ∈ S, if supp j.2 = {i} then val a b S t j * v i ^ deg j.2 else 0) +
      cross a b S t j v := by
  rcases Nat.lt_or_ge (supp j.2).card 2 with sm|lg
  · by_cases e : supp j.2 = ∅
    · have he (i : Fin n) : (∅ : Finset (Fin n)) ≠ {i} := by intro hh; simpa using (show i ∈ (∅ : Finset (Fin n)) by rw [hh];simp)
      simp [cross,mono_empty e,val,keep,e,he]
    · have o : (supp j.2).card = 1 := by
        have := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
        omega
      obtain ⟨i,hi⟩ := card_eq_one.mp o
      by_cases h : i ∈ S <;> simp [cross,mono_single hi,val,keep,hi,h]
  · have h (i : Fin n) : supp j.2 ≠ {i} := by
      intro he
      simp [he] at lg
    have ne : supp j.2 ≠ ∅ := by intro he; simp [he] at lg
    simp [cross,lg,h,ne]

theorem split_poly (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n)) (t : ι → ℝ) (v : Vec n) :
    poly t (slots a b S v) =
      frozen a b t + (∑ i ∈ S, oneRow a b S t i (v i)) + ∑ j, cross a b S t j v := by
  rw [expand]
  change ∑ j, val a b S t j * mono j.2 v = _
  simp_rw [split_term, sum_add_distrib]
  unfold frozen oneRow
  rw [sum_comm (s:=S)]

def phaseCoeff (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n))
    (t : ι → ℝ) (u : Vec n) (i : Fin n) (l : Fin 6) :=
  (if l = 0 then u i else 0) +
  ∑ j : Term ι n, if supp j.2 = {i} ∧ deg j.2 = l.val+1 then val a b S t j else 0

theorem linear_kept (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n))
    (t : ι → ℝ) (u : Vec n) (i : Fin n) : phaseCoeff a b S t u i 0 = u i := by
  have h (j : Term ι n) : ¬(supp j.2 = {i} ∧ deg j.2 = 1) := by
    rintro ⟨e,d⟩
    have := deg_lo (show i ∈ supp j.2 by simp [e])
    omega
  simp [phaseCoeff,h]

theorem phase_exact (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n))
    (t : ι → ℝ) (u : Vec n) (i : Fin n) (x : ℝ) :
    phase (phaseCoeff a b S t u i) x = u i * x + oneRow a b S t i x := by
  unfold phase phaseCoeff oneRow
  simp only [add_mul, sum_add_distrib, sum_mul]
  rw [sum_comm (s:=univ) (t:= (univ : Finset (Term ι n)))]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true,Fin.val_zero,zero_add,pow_one]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases e : supp j.2 = {i}
  · have lo := deg_lo (show i ∈ supp j.2 by simp [e])
    have hi := deg_hi j.2
    let d : Fin 6 := ⟨deg j.2 - 1,by omega⟩
    have eq (l : Fin 6) : deg j.2 = l.val + 1 ↔ l = d := by
      rw [Fin.ext_iff]; unfold d; simp; omega
    have dd : d.val+1 = deg j.2 := by unfold d; simp; omega
    simp [e,eq,dd]
  · simp [e]

end Cubic
end Uniform
end HD44.Six
