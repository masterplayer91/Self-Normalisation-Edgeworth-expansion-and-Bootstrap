import HD44.FittedTransform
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

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

def clean (Y : Rows n p) (I : Finset (Fin p)) (i : Fin n) :=
  ∀ j ∈ I, |Y i j| ≤ Hcore n p
def retained (Y : Rows n p) (I : Finset (Fin p)) : Rows n p :=
  fun i j => if clean Y I i then tiny Y i j else 0

theorem loss_entry (Y : Rows n p) (I : Finset (Fin p)) (i : Fin n) (j k : Fin p) :
    mu n p * |retained Y I i j * retained Y I i k - tiny Y i j * tiny Y i k| ≤
      ∑ d ∈ I, marked (Hcore n p) d (Y i) := by
  by_cases h : clean Y I i
  · simpa [retained,h] using (sum_nonneg (s:=I) fun j _ => (show 0 ≤ marked (Hcore n p) j (Y i) from mark_nn _ _))
  · simp only [retained,if_neg h,zero_mul,zero_sub,abs_neg]
    have pay := prod_scale (mu_pos (n:=n) (p:=p)) core_id (Y i j) (Y i k)
    refine pay.trans ?_
    unfold clean at h
    push_neg at h
    obtain ⟨l,hl,e⟩ := h
    have v := single_le_sum (s:=I) (f:=fun j => marked (Hcore n p) j (Y i))
      (fun j _ => mark_nn _ _) hl
    simpa only [marked,if_pos e] using v

theorem retained_gram (reg : Regular P M Y) (I : Finset (Fin p)) (j k : Fin p) :
    mu n p * |gram (retained Y I) j k - n*correl P j k| ≤
    (I.card+1:ℝ) * coreBound n p M := by
  have nn (i : Fin p) : 0 ≤ number (Hcore n p) i Y := sum_nonneg fun _ _ => mark_nn _ _
  have ct (i : Fin p) : number (Hcore n p) i Y ≤ coreBound n p M :=
    (le_mul_of_one_le_left (nn i) reg.lg).trans (reg.reg.1 i)
  have cost : mu n p * |gram (retained Y I) j k - gram (tiny Y) j k| ≤
      I.card * coreBound n p M := by
    rw [gram,gram,←sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) mu_pos.le).trans ?_
    rw [mul_sum]
    refine (sum_le_sum fun i _ => loss_entry Y I i j k).trans ?_
    rw [sum_comm]
    exact (sum_le_sum (s:=I) (fun i _ => ct i)).trans_eq (by simp)
  have w : mu n p * |gram (tiny Y) j k - n*correl P j k| ≤ coreBound n p M :=
    reg.reg.2.2 j k
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (gram (tiny Y) j k) _) mu_pos.le).trans ?_
  linarith only [cost,w]

theorem retained_four (reg : Regular P M Y) (I : Finset (Fin p)) (j : Fin p) :
    ∑ i, retained Y I i j ^ 4 ≤ (4+2*M)*n := by
  have h : ∑ i,retained Y I i j ^ 4 ≤ ∑ i,tiny Y i j ^ 4 := by
    apply sum_le_sum;intro i _
    unfold retained;split
    · exact le_rfl
    · simp;positivity
  refine h.trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos (mu_pos (n:=n) (p:=p)) 2)
  refine le_trans (reg.reg.2.1 j) ?_
  rw [coreBound,←mu_sq]
  exact le_of_eq (by ring)

def project (Y : Rows n p) (d : Vec p) : Vec n := fun i => ∑ j,d j * Y i j
def On (d : Vec p) (I : Finset (Fin p)) := ∀ j, j ∉ I → d j = 0

theorem project_on (Y : Rows n p) (hd : On d I) (i : Fin n) :
    project Y d i = ∑ j ∈ I,d j * Y i j := by
  symm
  apply sum_subset (subset_univ I)
  intro j _ e
  simp [hd j e]

theorem proj_agree (rs : goalRate n p < 1) (hd : On d I) (i : Fin n) :
    (project (retained Y I) d i)^2 ≤ (project (trim Y) d i)^2 := by
  by_cases h : clean Y I i
  · rw [project_on _ hd,project_on _ hd]
    apply le_of_eq;congr 1
    apply sum_congr rfl
    intro j hj
    have e := h j hj
    simp [retained,h,tiny,trim,core,not_lt.mpr e,not_lt.mpr (e.trans (core_le_cut rs))]
  · simp [project,retained,h,sq_nonneg]

end Cubic
end Uniform
end HD44.Six
