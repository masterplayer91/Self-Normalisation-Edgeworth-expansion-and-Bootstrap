import HD44.BlockDecay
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

/-- Each factor contributes a frozen constant or a single active row square. -/
abbrev Pick (n : ℕ) := Fin 3 → Option (Fin n)
abbrev Term (ι : Type) (n : ℕ) := ι × Pick n
abbrev Tensor (ι : Type) (n : ℕ) := ι → Fin 3 → Fin n → ℝ
abbrev Base (ι : Type) := ι → Fin 3 → ℝ

def atom : Option (Fin n) → Finset (Fin n)
  | none => ∅
  | some i => {i}

def supp (z : Pick n) := univ.biUnion fun l => atom (z l)
def deg (z : Pick n) := ∑ l, if (z l).isSome then 2 else 0

def sqAt (v : Vec n) : Option (Fin n) → ℝ
  | none => 1
  | some i => v i ^ 2

def mono (z : Pick n) (v : Vec n) := ∏ l, sqAt v (z l)
variable {z : Pick n} {i : Fin n} {S : Finset (Fin n)}
theorem belongs : i ∈ supp z ↔ ∃ l, z l = some i := by
  simp only [supp,mem_biUnion,mem_univ,true_and]
  apply exists_congr
  intro l
  cases z l <;> simp [atom,eq_comm]

theorem card_supp (z : Pick n) : (supp z).card ≤ 3 := by
  refine card_biUnion_le.trans ?_
  have h : ∀ l, (atom (z l)).card ≤ 1 := by
    intro l
    cases z l <;> simp [atom]
  exact (sum_le_sum fun l _ => h l).trans (by simp)

theorem deg_lo (e : i ∈ supp z) : 2 ≤ deg z := by
  obtain ⟨l,hl⟩ := belongs.mp e
  refine le_trans ?_ (single_le_sum (f:=fun j => if (z j).isSome then 2 else (0:ℕ))
    (fun j _ => Nat.zero_le _) (mem_univ l))
  simp [hl]

theorem deg_hi (z : Pick n) : deg z ≤ 6 := by
  have h (l : Fin 3) : (if (z l).isSome then 2 else (0:ℕ)) ≤ 2 := by split <;> decide
  exact (sum_le_sum fun l _ => h l).trans (by simp)

theorem mono_single (e : supp z = {i}) (v : Vec n) : mono z v = v i ^ deg z := by
  unfold mono deg
  rw [← Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro l _
  cases h : z l with
  | none => simp [sqAt]
  | some j =>
    have m : j ∈ supp z := belongs.mpr ⟨l,h⟩
    have : j = i := by simpa [e] using m
    simp [this,sqAt]

theorem mono_empty (e : supp z = ∅) (v : Vec n) : mono z v = 1 := by
  apply prod_eq_one
  intro l _
  cases h : z l with
  | none => rfl
  | some j =>
    have m : j ∈ supp z := belongs.mpr ⟨l,h⟩
    simp [e] at m

theorem mono_changed (e : i ∉ supp z) (v : Vec n) (a : ℝ) :
    mono z (setAt i v a) = mono z v := by
  apply prod_congr rfl
  intro l _
  cases h : z l with
  | none => rfl
  | some j =>
    have ne : j ≠ i := fun eq => e (belongs.mpr ⟨l,eq ▸ h⟩)
    simp [sqAt,setAt,ne]

def part (b : ℝ) (a : Vec n) : Option (Fin n) → ℝ
  | none => b
  | some i => a i

def coef (a : Tensor ι n) (b : Base ι) (j : Term ι n) :=
  ∏ l, part (b j.1 l) (a j.1 l) (j.2 l)

def keep (S : Finset (Fin n)) (z : Pick n) : ℝ := if supp z ⊆ S then 1 else 0

theorem keep_prod (S : Finset (Fin n)) (z : Pick n) :
    (∏ l, if atom (z l) ⊆ S then (1:ℝ) else 0) = keep S z := by
  rw [prod_boole]
  simp [keep,supp,biUnion_subset_iff_forall_subset]

def slots (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n)) (v : Vec n) : Base ι :=
  fun j l => b j l + ∑ i ∈ S, a j l i * (v i)^2

def poly (r : ι → ℝ) (Y : Base ι) := ∑ j,r j * ∏ l,Y j l

theorem expand (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n)) (v : Vec n) (r : ι → ℝ) :
    poly r (slots a b S v) = ∑ j : Term ι n, r j.1 * coef a b j * keep S j.2 * mono j.2 v := by
  let f (j : ι) (l : Fin 3) (i : Option (Fin n)) :=
    part (b j l) (a j l) i * (if atom i ⊆ S then (1:ℝ) else 0) * sqAt v i
  have eq (j : ι) (l : Fin 3) : slots a b S v j l = ∑ i, f j l i := by
    rw [Fintype.sum_option]
    simp [slots,f,atom,part,sqAt,mul_ite,ite_mul,← Finset.sum_filter]
  unfold poly
  simp_rw [eq]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fintype.prod_sum (f j), mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [f,prod_mul_distrib,keep_prod,coef,mono,mul_assoc]

end Cubic
end Uniform
end HD44.Six
