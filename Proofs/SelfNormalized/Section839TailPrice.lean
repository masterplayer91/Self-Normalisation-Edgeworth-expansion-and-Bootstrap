import SelfNormalized.Section839TailScales
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open WildCountSupport.Specification (correl)
variable {k m n p : ℕ}
variable {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K η s g C H c d a b r R t : ℝ}
set_option maxHeartbeats 2100000

variable [NeZero p] [NeZero n]

/-- In the central range the exponential part of the scalar bound
retains exp(-s²/2), paying a constant for both the skewness error and
the leave-one-out shift. -/
theorem central_exponent (h:Response.Central P F M κ U η (Response.height η p) s)
    (mn:0≤M) (hn:2≤n) (small:logSize n p^3/n≤1) (hs:3≤s) :
    let t:=deletionCut p s
    exp (numeratorRate M*(t+1)^3/√(((n-1:ℕ):ℝ)) + (1-t^2)/2) ≤
      exp (exponentCost M η)*exp (-(s^2)/2) := by
  intro t
  have sc:=central_location (n:=n) h hs
  have s0:=zero_le_one.trans (Response.fac_one η)
  have ti:0≤t:=sqrt_nonneg _
  have q:=survivor_cubic hn small mn ti sc.2
  have x:=deletion_exp hs s0 sc.1
  rw [←exp_add,exp_le_exp]
  unfold exponentCost
  exact (add_le_add q x).trans_eq (by ring)

/-- The scalar tail price accounts for p coordinates at total cost O(D). -/
theorem central_price (h:Response.Central P F M κ U η (Response.height η p) s)
    (mn:0≤M) (hn:2≤n) (small:logSize n p^3/n≤1) (hs:3≤s) :
    (p:ℝ)*scalarTailPrice M (n-1) (deletionCut p s) ≤ tailCost M U η * logSize n p := by
  let t:=deletionCut p s
  have tn:0≤t:=sqrt_nonneg _
  have b:=(survivor_exp hn small (denominator_pos mn)).trans
    (le_mul_of_one_le_right (exp_pos _).le (logSize_ge_one n p))
  have a:=mul_le_mul_of_nonneg_left (central_exponent h mn hn small hs)
    (show 0≤(t+1)*(p:ℝ) by positivity)
  have c:=mul_le_mul_of_nonneg_left (central_absorb (n:=n) h hs) (exp_pos (exponentCost M η)).le
  have eq:(t+1)*(p:ℝ)*(exp (exponentCost M η)*exp (-(s^2)/2)) =
      exp (exponentCost M η)*((t+1)*((p:ℝ)*exp (-(s^2)/2))) :=by ring
  have z:=(a.trans_eq eq).trans c
  have y:=add_le_add (mul_le_mul_of_nonneg_left b (by norm_num: (0:ℝ)≤4))
    (mul_le_mul_of_nonneg_left z (by positivity: (0:ℝ)≤4*(1+exp 1)))
  dsimp only [t,numeratorRate,denominatorRate] at y
  unfold scalarTailPrice tailCost denominatorRate
  linarith only [y]

end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
