import ActualOneMark
import GrowingMarkLaws
namespace SelfNormalized.ActualMarkSeparation
open MeasureTheory Real Filter Set ProbabilityTheory DeletedGaussianTail PositiveScalar Student MomentSeparation
open scoped Topology
noncomputable section
variable {Ω:ℕ→Type*} [∀n,MeasurableSpace (Ω n)] (μ:∀n,Measure (Ω n)) [∀n,IsProbabilityMeasure (μ n)]
variable (m:ℕ→ℕ) (x:ℕ→ℝ) (g:∀n,Ω n→Fin (m n)→ℝ) (Z:∀n,Ω n→ℝ)
def shifted (n:ℕ) (a:ℝ):ℝ := (μ n).real {ω | x n < ActualOneMark.stat (g n ω) (Z n ω+a*sqrt (m n)/x n)}
def single {ι:Type*} [Fintype ι] (W:Weights ι) (a:ι→ℝ) (n:ℕ):ℝ :=
 average W (fun j=>(shifted μ m x g Z n (a j)+shifted μ m x g Z n (-a j))/2)
variable (hm:Tendsto m atTop atTop) (hx:Tendsto x atTop atTop)
    (big:Tendsto (fun n=>(m n:ℝ)/(x n)^4) atTop atTop)
    (hg:∀n,MeasurePreserving (g n) (μ n) (iidNormal (m n)))
    (hz:∀n,MeasurePreserving (Z n) (μ n) (gaussianReal 0 1))
include hm hx big hg hz in
theorem tail {ι:Type*} [Fintype ι] (W:Weights ι) (a:ι→ℝ) :
 Tendsto (fun n=>single μ m x g Z W a n/Q (x n)) atTop (𝓝 (average W (SharpSeparation.growingResponse ∘ a))) := by
  have one (b:ℝ):Tendsto (fun n=>shifted μ m x g Z n b/Q (x n)) atTop (𝓝 (exp (b-b^2/2))) :=
    ActualOneMark.tail m x b hm hx big g Z hg hz
  have both (b:ℝ):Tendsto (fun n=>(shifted μ m x g Z n b/Q (x n)+shifted μ m x g Z n (-b)/Q (x n))/2)
        atTop (𝓝 (SharpSeparation.growingResponse b)) := by
    have h:=((one b).add (one (-b))).div_const 2
    convert h using 2
    unfold SharpSeparation.growingResponse
    rw [cosh_eq,mul_div_assoc',mul_add,←exp_add,←exp_add]
    congr 2 <;> congr 1 <;> ring
  have h:=tendsto_finset_sum Finset.univ (fun j _=>(both (a j)).const_mul (W.mass j))
  apply h.congr
  intro n
  unfold single MomentSeparation.average
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp
  ring
end
end SelfNormalized.ActualMarkSeparation
#print axioms SelfNormalized.ActualMarkSeparation.tail
