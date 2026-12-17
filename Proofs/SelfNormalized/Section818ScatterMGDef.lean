import Theorem43SingleEven
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n:ℕ} {ν:ProbabilityMeasure ℝ} {A B D L σ t r:ℝ}

def U (d w:Vec n):=∑i,d i*w i
def V (d w:Vec n):=(∑i,(d i*w i)^2)-1

def linearFee (B R:ℝ):=(4+exp 1)*exp (R*B)*B^3
def crossFee (B R:ℝ):=exp (R*B)*B^3
def squareFee (B R:ℝ):=exp (R*B)*exp (R*B^2)*B^4
def capSize (A L:ℝ):=L*A+L*(A^2+1)
def cost (A B L:ℝ):=
  let R:=capSize A L
  L^2*A/2 + L*(A+1) + linearFee B R*(L^3*A) +
    crossFee B R*(L^2*(A+√A)) + squareFee B R*(2*L^2*(A^2+1))

theorem cost_nonneg (an:0≤A) (bn:0≤B) (ln:0≤L) : 0≤cost A B L:=by
  unfold cost linearFee crossFee squareFee; dsimp only; positivity

end OrdinaryWildThreeHalves.EvenFit.Scatter
