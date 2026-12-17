import HD44.XModel
import HD44.XHEDef
import HD44.XScalar
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open Uniform.Cubic.Weighted
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z W : Ω → ℂ} {t : Ω → ℝ} {r e u h H : ℝ}

variable {A B C D U V : ℂ}


variable {ι : Type} [Fintype ι]

def blend (z : ι → ℂ) (Y : ι → Ω → ℂ) (x : Ω) := ∑ i, z i * Y i x
theorem blend_prod (μ : Measure Ω) (z : ι → ℂ) (X : Ω → ℂ) (Y : ι → Ω → ℂ) :
    expect μ (fun x => X x * blend z Y x) = ∑ i,z i*expect μ (fun x => X x * Y i x) := by
  simp only [blend,mul_sum,mul_left_comm (X _) (z _),E_sum,E_mul]
theorem blend_pair (μ : Measure Ω) (z : ι → ℂ) (Y Z : ι → Ω → ℂ) :
    expect μ (fun x => blend z Y x * blend z Z x) =
      ∑ i, ∑ j,z i*z j*expect μ (fun x => Y i x*Z j x) := by
  simp only [blend,sum_mul]
  simp only [mul_sum,E_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mul_mul_mul_comm (z i) _ (z j),E_mul]

theorem blend_formula (n : ℕ) (μ : Measure Ω) (z : ι → ℂ) (X : Ω → ℂ)
    (Y : ι → Ω → ℂ) (A : ℂ) (σ : ι → ℂ) :
    modified n μ X (blend z Y) A (∑ i,z i*σ i) =
    qMark univ (modelZero n μ X A) (fun i => modelOne n μ X A (Y i) (σ i))
      (fun i j => modelTwo n μ X (Y i) (Y j) (σ i) (σ j)) z := by
  have h (x : Ω) : p4 (X x) (blend z Y x) 0 0 =
      X x^4/24+(X x^2*blend z Y x)/2 + (blend z Y x*blend z Y x)/2 := by
    unfold p4; ring
  let a := expect μ (fun x => X x^3)
  have u : (∑ i,z i * ((n:ℂ) * (expect μ (fun x => X x^2 * Y i x)/2 - A*σ i) +
     (n:ℂ)^2 * (a/6) * expect μ (fun x => X x*Y i x))) =
     (n:ℂ) * ((∑ i,z i * expect μ (fun x => X x^2 * Y i x))/2 - A*(∑ i,z i*σ i)) +
     (n:ℂ)^2 * (a/6) * (∑ i,z i * expect μ (fun x => X x*Y i x)) := by
    simp only [mul_sum,sum_div,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl; intros;ring
  have v : (∑ i,∑ j,z i*z j * modelTwo n μ X (Y i) (Y j) (σ i) (σ j)) =
      (n:ℂ)/2*((∑ i, ∑ j,z i*z j*expect μ (fun x => Y i x*Y j x)) - (∑ i,z i*σ i)^2) +
        (n:ℂ)^2/2 * (∑ i,z i*expect μ (fun x => X x*Y i x))^2 := by
    simp only [sq,sum_mul,mul_sum,←sum_sub_distrib,←sum_add_distrib,modelTwo]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp only [qMark,modified,modelZero,modelOne,h,E_add,E_div,blend_pair,blend_prod,v]
  dsimp [a] at u
  rw [u]
  ring

def thirdOne (n : ℕ) (μ : Measure Ω) (X Z : Ω → ℂ) :=
  (n:ℂ)*expect μ (fun x => X x^2/2*Z x) +
    ((n:ℂ)*expect μ (fun x => X x^3/6))*((n:ℂ)*expect μ (fun x => X x*Z x))
def thirdTwo (n : ℕ) (μ : Measure Ω) (X Y Z : Ω → ℂ) :=
  (n:ℂ)*expect μ (fun x => Y x * Z x) +
    ((n:ℂ)*expect μ (fun x => X x*Y x))*((n:ℂ)*expect μ (fun x => X x*Z x))
def thirdForm (n : ℕ) (μ : Measure Ω) (X Y Z : Ω → ℂ) :=
  oddSlot n (expect μ (fun x => X x^3/6 + X x * Y x)) (cross4 μ X Z) (cross5 μ X Y Z)
theorem third_formula (n : ℕ) (μ : Measure Ω) (z : ι → ℂ) (X : Ω → ℂ)
    (Y Z : ι → Ω → ℂ) :
    thirdForm n μ X (blend z Y) (blend z Z) =
      qMark univ 0 (fun i => thirdOne n μ X (Z i))
        (fun i j => thirdTwo n μ X (Y i) (Z j)) z := by
  simp only [thirdForm,oddSlot,cross4,cross5,add_mul,E_add,blend_pair,blend_prod,
    qMark,zero_add,thirdOne,thirdTwo]
  rw [mul_add (n:ℂ) _ (∑ i, z i * expect μ (fun x => X x*Y i x)),add_mul _ _ ((n:ℂ) * ∑ i, z i * expect μ (fun x => X x*Z i x)), mul_add (n:ℂ) _ (∑ i, ∑ j,z i*z j*expect μ (fun x => Y i x*Z j x)),add_add_add_comm]
  congr 1
  · simp only [mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intros; ring
  · simp only [mul_sum _ _ (n:ℂ)]
    rw [sum_mul]
    simp only [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

end HD44.Six.Counts.SparseRank.Pop
