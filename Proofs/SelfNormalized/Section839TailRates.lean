import SelfNormalized.Section839TailCentral
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open WildCountSupport.Specification (correl)
variable {k m n p : ℕ}
variable {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K η s g C H c d a b r R t : ℝ}
set_option maxHeartbeats 2100000

open Base
open OrdinaryWildThreeHalves.EvenFit.Moving (weight)
variable {ι : Type*} [Fintype ι] {τ ρ u Λ f charge L₀ Q X T V β B₀ : ℝ}
variable {ω:Fin p→ℝ}
set_option maxHeartbeats 4400000

/-- Remove τ from the class constant by compactness of the allowed
fourth-moment interval. -/
def uniformRate (M B L₀ B₀ L C H Λ b:ℝ) :=
  1+|sSup ((fun t=>rateConstant M t (L₀*1) B₀ (L₀^2) L C H Λ b) ''
    Set.Icc (-(B^4)) (B^4))|

theorem uniformRate_pos (M B L₀ B₀ L C H Λ b:ℝ):0<uniformRate M B L₀ B₀ L C H Λ b:=by
  unfold uniformRate; positivity

theorem rate_cap (ct:|τ|≤B^4) (M L₀ B₀ L C H Λ b:ℝ):
    rateConstant M τ (L₀*1) B₀ (L₀^2) L C H Λ b ≤ uniformRate M B L₀ B₀ L C H Λ b := by
  let F := fun t=>rateConstant M t (L₀*1) B₀ (L₀^2) L C H Λ b
  have cm:Continuous F:=by
    unfold F rateConstant padCost Calibration.charge widthCost markCost energy factor
    fun_prop
  have bd := (isCompact_Icc (a:=-(B^4)) (b:=B^4)).bddAbove_image cm.continuousOn
  have x:=le_csSup bd (Set.mem_image_of_mem F (show τ ∈ Set.Icc (-(B^4)) (B^4) from abs_le.mp ct))
  exact x.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))

def axisCost (M K η L₀:ℝ) :=
  |Response.lowCount K η|+fee M L₀ 1 (2+2*L₀)*|Response.densityCost K η|

theorem axisCost_nonneg (M K η L₀:ℝ):0≤axisCost M K η L₀:=by
  unfold axisCost fee;positivity

def linearCost (L₀ V T:ℝ) := 5/2*T + 6*(L₀+2)*|V| + 3

def fullCost (M K η L₀ X T:ℝ) :=
  (1+4*(1+M)*L₀^4 + M/1^4*tailBudget M K η +
    axisCost M K η L₀*X*linearCost L₀ (markCost (M+1) (L₀*1) (L₀^2)) T) + T

variable [NeZero n] [NeZero p]
theorem axes_low (h:Response.Central P F M κ K η (Response.height η p) s)
    (hs:s≤3) (L₀:ℝ) :
    1*(p:ℝ)≤axisCost M K η L₀*densityScale p:=by
  rw [one_mul]
  have dl:1≤densityScale p:=le_add_of_nonneg_right (sqrt_nonneg _)
  apply (h.low_count hs).trans
  refine (le_abs_self _).trans (le_trans ?_ (le_mul_of_one_le_right
      (axisCost_nonneg _ _ _ _) dl))
  unfold axisCost fee
  exact le_add_of_nonneg_right (by positivity)

theorem axes_high (h:Response.Central P F M κ K η (Response.height η p) s) (L₀:ℝ) :
    fee M L₀ 1 (2+2*L₀)*exp (-(s^2)/2)*(p:ℝ)≤axisCost M K η L₀*densityScale p:=by
  rw [mul_assoc,mul_comm (exp _)]
  let f:=fee M L₀ 1 (2+2*L₀)
  have fn:0≤f:=exp_nonneg _
  apply (mul_le_mul_of_nonneg_left h.discount fn).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_abs_self _) fn).trans (le_add_of_nonneg_left (abs_nonneg _)))
    (by unfold densityScale;positivity)

theorem sum_price {G:Fin p→ℝ} {W:ℝ}
    (ln:0≤L₀) (sl:|s|≤L₀*√(logSize n p)) (tn:0≤T)
    (cap:densityScale p*(2*β)+(rate n p)^2 ≤ T*(logSize n p^3/n))
    (wn:0≤W) (axes:W*(p:ℝ)≤A*densityScale p) (xn:0≤X) (fg:∀j,0≤G j ∧ G j≤X):
    let D:=logSize n p
    let Z:=5*β+2*(|s|+1/densityScale p+1)*(V*(D/n))+D^2/n
    W*(∑j,G j*Z) ≤ A*X*linearCost L₀ V T*(D^3/n):=by
  intro D Z
  let q:=densityScale p
  have qp:0<q:=by unfold q densityScale; positivity
  have gn:=sum_nonneg (s:=univ) (fun j _=>(fg j).1)
  have gr:=sum_le_sum (s:=univ) (fun j _=>(fg j).2)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at gr
  have gx:W*(∑j,G j)/q ≤ A*X:=by
    rw [div_le_iff₀ qp]
    apply (mul_le_mul_of_nonneg_left gr wn).trans
    rw [←mul_assoc,mul_right_comm A]
    exact mul_le_mul_of_nonneg_right axes xn
  have v:q*Z ≤ linearCost L₀ V T*(D^3/n):=scalar_rate ln sl cap
  have vp:0≤linearCost L₀ V T*(D^3/n):=by
    have dn:0≤D:=zero_le_one.trans (logSize_ge_one _ _)
    unfold linearCost
    positivity
  have eq:W*(∑j,G j*Z) = W*(∑j,G j)/q*(q*Z) := by
    rw [←Finset.sum_mul,←mul_assoc W,←mul_assoc (W*(∑j,G j)/q),div_mul_cancel₀ _ qp.ne']
  rw [eq,mul_assoc (A*X)]
  exact (mul_le_mul_of_nonneg_left v (div_nonneg (mul_nonneg wn gn) qp.le)).trans
    (mul_le_mul_of_nonneg_right gx vp)

end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
