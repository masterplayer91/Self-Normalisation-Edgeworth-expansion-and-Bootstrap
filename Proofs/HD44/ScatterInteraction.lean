import HD44.OneRowTerms
import HD44.ScatterWeight
import HD44.JointTails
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

def clip4 (v : Vec n) : Vec n := fun i => min 4 (max (-4) (v i))

theorem clipped (v : Vec n) (i : Fin n) : |clip4 v i| ≤ 4 := by
  unfold clip4
  exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

theorem clip_id (e : ∀ i, |v i| ≤ 4) : clip4 v = v := by
  ext i; obtain ⟨l,h⟩ := abs_le.mp (e i)
  simp [clip4,max_eq_right l,min_eq_right h]

theorem supported (hw : Weight ν) (hv : ν = W₁ ∨ ν = W₂) (α : Vec n) :
    ∀ᵐ x ∂indRows (fun i => tiltedW ν hw (α i)), ∀ i, |x i| ≤ 4 := by
  have h : ∀ᵐ z ∂(ν : Measure ℝ), |z| ≤ 4 := by
    rcases hv with rfl|rfl
    · exact Mill.support1
    · exact Mill.support2
  apply ae_all_iff.mpr
  intro i
  have e : ∀ᵐ z ∂(tiltedW ν hw (α i) : Measure ℝ), |z| ≤ 4 :=
    (tilted_absolutelyContinuous (ν:Measure ℝ) (fun z => α i*z)).ae_le h
  exact (Measure.tendsto_eval_ae_ae (μ:=fun j => (tiltedW ν hw (α j) : Measure ℝ))
    (i:=i)).eventually e

def pair (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I
def interaction (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n)) (r t : ι → ℝ)
    (j : Term ι n) (v : Vec n) :=
  pair (val a b S r j * mono j.2 (clip4 v)) (cross a b S t j (clip4 v))

def upper (a : Tensor ι n) (B : ℝ) (S : Finset (Fin n)) (r t : ι → ℝ) (j : Term ι n) :=
  bill1 a B r S j + if 2 ≤ (supp j.2).card then bill1 a B t S j else 0

theorem local_uses (j : Term ι n) :
    Uses (supp j.2) (interaction a b S r t j) := by
  intro i h x y
  have eq : clip4 (setAt i x y) = setAt i (clip4 x) (min 4 (max (-4) y)) := by
    ext k;by_cases hi : k = i <;> simp [setAt,clip4,hi]
  simp only [interaction,cross,eq,mono_changed h]

theorem local_meas (j : Term ι n) : Measurable (interaction a b S r t j) := by
  have m : Measurable (fun x : Vec n => mono j.2 (clip4 x)) := by
    unfold mono
    apply Finset.measurable_prod
    intro l _
    cases j.2 l with
    | none => exact measurable_const
    | some i => simp only [sqAt,clip4]; fun_prop
  unfold interaction pair cross
  split <;> fun_prop

theorem local_bound (base : ∀ j l, |b j l| ≤ B) (j : Term ι n) (v : Vec n) :
    ‖interaction a b S r t j v‖ ≤ upper a B S r t j := by
  unfold interaction pair upper
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  refine add_le_add (fee_bound base (clipped v) _ _ _) ?_
  unfold cross
  split
  · exact fee_bound base (clipped v) _ _ _
  · exact (abs_zero.le)

theorem upper_sum (bp : 0 ≤ B) (budget : ∀ j l, ∑ i ∈ S, |a j l i| ≤ 8)
    (r t : ι → ℝ) :
    ∑ j,upper a B S r t j ≤ (∑ j,|r j|)*(B+16*8)^3 + Sel.cost supportBill (jointFee a B t) S := by
  unfold upper
  rw [sum_add_distrib,selected_sum]
  exact add_le_add (bill_sum bp (by norm_num) budget r) le_rfl

end Cubic
end Uniform
end HD44.Six
