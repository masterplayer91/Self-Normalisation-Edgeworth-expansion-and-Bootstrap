import SelfNormalized.Section839LocalTangent
import SelfNormalized.Section839TailFouTrials

/-! Fourth-moment control, frequency contraction, and the Gaussian smoothing
variance for the retained one-sided population calculation. The scalar bounds
are shared with the tilted characteristic function comparison. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves
set_option maxHeartbeats 3500000
namespace TwoSided
variable {α : Type*} [MeasurableSpace α]
theorem Charge.add {μ:Measure α} {f g:α→ℝ} {b c:ℝ} (u:Charge μ f b) (v:Charge μ g c):
    Charge μ (fun x=>f x+g x) (b+c) :=
  ⟨u.meas.add v.meas,fun x=>add_nonneg (u.nn _) (v.nn _),u.int.add v.int,by
     rw [integral_add u.int v.int];exact add_le_add u.est v.est⟩
theorem Charge.mul {μ:Measure α} {f:α→ℝ} {b c:ℝ} (u:Charge μ f b) (cn:0≤c):
    Charge μ (fun x=>c*f x) (c*b) :=
  ⟨u.meas.const_mul _,fun x=>mul_nonneg cn (u.nn _),u.int.const_mul _,by
     rw [integral_const_mul];exact mul_le_mul_of_nonneg_left u.est cn⟩
end TwoSided

namespace EvenFit
open TwoSided
variable {n k p m : ℕ} {P : ProbabilityMeasure (Vec p)} {M κ U : ℝ}
theorem sum_charge {α:Type*} [MeasurableSpace α] {μ:Measure α} {b:ℝ} {f:Fin k→α→ℝ}
    (h:∀j,Charge μ (f j) b):
    Charge μ (fun x=>∑j,f j x) (k*b) := by
  refine ⟨Finset.measurable_sum _ (fun j _=>(h j).meas),fun x=>sum_nonneg
    (fun j _=>(h j).nn x),integrable_finset_sum _ (fun j _=>(h j).int),?_⟩
  rw [integral_finset_sum _ (fun j _=>(h j).int)]
  simpa using (sum_le_sum (s:=univ) (fun j _=>(h j).est))
def pick (J:Fin k→Fin p) (y:Vec p):Vec k:=fun j=>y (J j)
def quart (J:Fin k→Fin p) (y:Vec p) := (k:ℝ)*∑j,y (J j)^4
theorem quart_charge (data:dataClass P M κ U) (J:Fin k→Fin p) :
    Charge (P:Measure (Vec p)) (quart J) (k*(k*M)) := by
  have c(j):Charge (P:Measure (Vec p)) (fun y=>y (J j)^4) M :=
    ⟨(measurable_pi_apply _).pow_const _,fun _=>by positivity,(data.1 (J j)).2.2.1,
      (data.1 (J j)).2.2.2⟩
  exact (sum_charge (f:=fun j (y:Vec p)=>y (J j)^4) c).mul (Nat.cast_nonneg k)

namespace Motion
variable {L b ρ : ℝ}
def wallet (I:Fin m→Fin p) (h:Vec p→ℝ) (y:Vec p) :=
  h y^2 + ((2:ℝ) + 2*quart I y)
def price (m:ℕ) (L M:ℝ) := L+(2+2*(m*(m*M)))

theorem wallet_charge {h:Vec p→ℝ} {L:ℝ} (sc:Score P h L)
    (data:dataClass P M κ U) (I:Fin m→Fin p) :
    Charge (P:Measure (Vec p)) (wallet I h) (price m L M) := by
  have hc:Charge (P:Measure (Vec p)) (fun _=>2) 2:=
    ⟨measurable_const,fun _=>by norm_num,integrable_const _,by simp⟩
  exact sc.second.add (hc.add ((quart_charge data I).mul (by norm_num:(0:ℝ)≤2)))

theorem wallet_bounds (I:Fin m→Fin p) (h:Vec p→ℝ) (y:Vec p) :
    let H:=|h y|
    let r:=size (pick I y)
    H^2≤wallet I h y ∧ H*r^2≤wallet I h y ∧ H*r≤wallet I h y ∧ r^3≤wallet I h y := by
  intro H r
  have a:0≤quart I y:=by unfold quart;positivity
  have b:r^4≤quart I y:=size_four _
  have l:r^2≤1+quart I y:=by nlinarith only [b,sq_nonneg (r^2-1/2)]
  have e:H^2=h y^2:=sq_abs _
  unfold wallet
  refine ⟨by linarith,?_,?_,?_⟩
  · nlinarith only [a,e,b,sq_nonneg (H-r^2),sq_nonneg H]
  · nlinarith only [a,e,l,sq_nonneg (H-r),sq_nonneg H]
  · nlinarith only [a,l,b,sq_nonneg (r-r^2),sq_nonneg (h y)]
def contraction (b ρ:ℝ) := min (cushion ρ) ((1-(ρ+cushion ρ)^2)/(8*b^2))

theorem contraction_pos (bp:0<b) (rn:0≤ρ) (ru:ρ<1) : 0<contraction b ρ := by
  have q:0<cushion ρ:=by unfold cushion;linarith
  have r:ρ+cushion ρ<1:=by unfold cushion;linarith
  exact lt_min q (div_pos (by nlinarith) (by positivity))
def jitter (n k:ℕ) (L ρ D:ℝ):=
    104*(k:ℝ)^2*D^2*(1+L)^2/(cushion ρ^2*(n:ℝ)^2)

end Motion

namespace Signed
open Motion
variable {ρ : ℝ}
def slack (ρ:ℝ):=ρ+cushion ρ
theorem slack_range (rn:0≤ρ) (ru:ρ<1): 0≤slack ρ ∧ slack ρ<1 := by
  unfold slack cushion;constructor <;>linarith
def contourSize (k:ℕ) (κ Y:ℝ) := 2 * (((1/κ)/κ) * ((k:ℝ) * Y^2) + k)
def geom (κ U:ℝ) := 2 * exp (U/2) * exp (1+(1/κ)/2) * √(π / ((1/U)/2))

def jitterV (n p k:ℕ) (L ρ:ℝ) : ℝ≥0 :=
  ⟨Motion.jitter n k L (slack ρ) (logSize n p),by unfold Motion.jitter;positivity⟩
def movement (k:ℕ) (κ U s d:ℝ) :=
  (k:ℝ)*(2*(1/κ+|log (√(π/((1/U)/2)))|+1)+1/κ)*(2*d)*(1+|s|)
def step (n p k:ℕ) (L ρ:ℝ) : ℝ :=
  √(2*(jitterV n p k L ρ:ℝ)*((k:ℝ)+1)*logSize n p)
def guardHeight (n:ℕ) (H T s D:ℝ) :=
  H/√n + |s|/(2*n)*H^2 + (|s|/2+√D*T)/n
def ceiling (n p:ℕ) (c:ℝ) := c*n/(logSize n p*√(logSize n p))
def height (n p:ℕ) (c:ℝ):=c*√(n:ℝ)/√(logSize n p)
def loss (k:ℕ) (D:ℝ):=(4*k+1)*exp (-(((k:ℝ)+1)*D))
end Signed
end EvenFit
end OrdinaryWildThreeHalves
