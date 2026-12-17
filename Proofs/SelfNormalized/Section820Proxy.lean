import SelfNormalized.Section819RefitJoint
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

def filler (n p:ℕ) (b:ℝ):=1+b*√n/√(logSize n p)+b*√n/((truncOrder (rate n p):ℝ)*√(logSize n p))

open scoped Classical in
def bandProxy (b₀ b:ℝ) (x:Rows n p) (w:Vec n):Rows n p:=
  fun i j=>if j∈keepColumns b₀ x then resample x w i j else filler n p b

variable {b₀ b:ℝ}
theorem proxy_eq {x:Rows n p} (b:ℝ) (w:Vec n) {j:Fin p} (g:j∈keepColumns b₀ x)
    (i:Fin n):bandProxy b₀ b x w i j=resample x w i j:=by
  simp [bandProxy,g]

theorem proxy_out {x:Rows n p} (b:ℝ) (w:Vec n) {j:Fin p} (g:j∉keepColumns b₀ x)
    (i:Fin n):bandProxy b₀ b x w i j=filler n p b:=by
  simp [bandProxy,g]

theorem filler_high (n p:ℕ) (bn:0≤b):
    b*√n/√(logSize n p)< |filler n p b| ∧
    b*√n/((truncOrder (rate n p):ℝ)*√(logSize n p))< |filler n p b|:=by
  have z:0≤b*√n/√(logSize n p):=by positivity
  have y:0≤b*√n/((truncOrder (rate n p):ℝ)*√(logSize n p)):=by positivity
  unfold filler
  rw [abs_of_nonneg (by positivity)]
  constructor <;> linarith

theorem proxy_mem [NeZero n] (bn:0≤b) (b₀:ℝ) (x:Rows n p) (w:Vec n) (j:Fin p):
    j∈keepColumns b (bandProxy b₀ b x w) ↔ j∈keepColumns b₀ x ∧ j∈keepColumns b (resample x w):=by
  by_cases h:j∈keepColumns b₀ x
  · rw [and_iff_right h,mem_keep,mem_keep]
    simp only [omittedColumn,Set.mem_setOf_eq,proxy_eq b w h]
  · rw [iff_false_intro (fun e=>h e.1 : ¬ (j∈keepColumns b₀ x ∧ j∈keepColumns b (resample x w))),
      iff_false,mem_keep,not_not]
    left
    simp only [proxy_out b w h,hit,if_pos (filler_high n p bn).1,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact_mod_cast (NeZero.pos n:1≤n)

end OrdinaryWildThreeHalves.EvenFit.One
