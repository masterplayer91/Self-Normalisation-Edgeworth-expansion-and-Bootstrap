import SelfNormalized.Section838FouTrial
import SelfNormalized.Section838FouDesign
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit
/-- The row norm enters the tangent expansion cubically, despite the
quadratic term in the characteristic exponent. -/
theorem tangent_radius_bound {k:ℕ} (a:Fin k→ℂ) (t:ℝ) (y:Vec k):
    ‖linearWave a y‖+sqrt ‖quadraticWave a t y‖ ≤ tangentRadius a t*size y:=by
  let s:=size y
  have sp:0≤s:=sqrt_nonneg _
  have sy:s^2=∑j,(y j)^2:=sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have co(j:Fin k):|y j|≤s:=by
    apply (sq_le_sq₀ (abs_nonneg _) sp).mp
    rw [sq_abs,sy]
    exact Finset.single_le_sum (s:=Finset.univ) (f:=fun l=>(y l)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ j)
  have l:‖linearWave a y‖≤(∑j,‖a j‖)*s:=by
    apply (norm_sum_le ..).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum;intro j _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (co j) (norm_nonneg _)
  have d:‖quadraticWave a t y‖≤(|t|/2*(∑j,‖a j‖))*s^2:=by
    refine (norm_sum_le ..).trans ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum;intro j _
    rw [norm_mul,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    norm_num only [Complex.norm_ofNat]
    have e:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (co j) 2) (show 0≤‖a j‖*|t|/2 by positivity)
    exact e.trans_eq (by ring)
  have h:=add_le_add l (sqrt_le_sqrt d)
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq sp] at h
  exact h.trans_eq (by unfold tangentRadius;ring)



namespace One.Refit
variable {n k p:ℕ} {B M κ U:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t q α:ℝ)
theorem scaled_marks (B:ℝ) (a:Fin k→ℂ) (V:ℝ) (h:tangentRadius a t≤V) :
    (∑ i,polyCost B (quadCoeff P A x q α a i) (cubeCoeff P A x q α a i)^2)≤
      V^2*marksFee P A x q α B:=by
  have e:‖∑j,a j‖≤V:=(norm_sum_le ..).trans ((le_add_of_nonneg_right (sqrt_nonneg _)).trans h)
  unfold marksFee
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) e 2)
    (sq_nonneg _))
  unfold quadCoeff cubeCoeff polyCost
  simp only [norm_mul]
  exact le_of_eq (by ring)

theorem bill_le [NeZero n] (a:Fin k→ℂ) (bn:0≤B) (R:Table k) (diag:∀j,R j j=1)
    {U:ℝ} (bound:(B+1)*tangentRadius a t≤U) (sm:total (raw J x-R)≤1):
    bill P A J x t q α a B ≤ frequencyFee (B:=B) P A x q α J U:=by
  let z:=zRow a J x
  let d:=dRow a t J x
  let r:=fun i=>(B+1)*radius (z i) (d i)
  let y:=centeredDesign J x
  have rp(i):0≤r i:=mul_nonneg (by positivity) (rnon _ _)
  have hl(i):r i ≤ U*size (y i):=by
    refine (mul_le_mul_of_nonneg_left (tangent_radius_bound a t (y i))
      (show 0≤B+1 by positivity)).trans ?_
    rw [←mul_assoc];exact mul_le_mul_of_nonneg_right bound (sqrt_nonneg _)
  have s (j:ℕ):(∑i,r i^j)≤U^j*(∑i,(size (y i))^j):=by
    rw [mul_sum]
    exact sum_le_sum fun i _=>(pow_le_pow_left₀ (rp i) (hl i) j).trans_eq (mul_pow ..)
  have s₂: (∑i,r i^2)≤U^2*(2*k) :=
    (s 2).trans (mul_le_mul_of_nonneg_left (design_trace J x R diag sm) (sq_nonneg _))
  have s₄: (∑i,r i^4)≤U^4*(16*k*blockFourth J x/n) :=
    (s 4).trans (mul_le_mul_of_nonneg_left (design_fourth J x) (by positivity))
  have u:=(le_mul_of_one_le_left (rad_pos a t) (by linarith:1≤B+1)).trans bound
  have :=price_pos
  refine (cost_quartic bn z d (fun i=>polyCost B (quadCoeff P A x q α a i) (cubeCoeff P A x q α a i))
    (fun i=>by unfold polyCost;positivity)).trans ?_
  exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left s₂ (by norm_num)))
    (mul_le_mul_of_nonneg_left (add_le_add s₄ (scaled_marks P A x t q α B a U u))
      (by norm_num)) (by positivity) (by positivity)

theorem scale_fee (B V:ℝ) {r:ℝ} (hr:1≤r):
    frequencyFee (B:=B) P A x q α J (V*r)≤r^6*frequencyFee (B:=B) P A x q α J V:=by
  have h₂:=pow_le_pow_right₀ hr (by decide:2≤6)
  have h₄:=pow_le_pow_right₀ hr (by decide:4≤6)
  have :=price_pos
  have z0:0≤blockFourth J x:=by unfold blockFourth;positivity
  have h:0≤marksFee P A x q α B:=by unfold marksFee;positivity
  unfold frequencyFee
  linarith only [mul_le_mul_of_nonneg_right h₄
    (show 0≤3*price*8*V^4*(16*k*blockFourth J x/n) by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0≤3*price*8*V^2*marksFee P A x q α B by positivity),
    mul_le_mul_of_nonneg_right h₄ (show 0≤18*V^2*(2*k)*8*V^2*marksFee P A x q α B by positivity)]
#print axioms bill_le


theorem scheduled_bill [NeZero n] (bn:0≤B) (data:dataClass P M κ U)
    (θ y:Vec k) {H:ℝ} (hH:1≤H) (th:energy θ≤k*H^2) (ts:|t|≤H)
    (small:total (raw J x - pop J P)≤1):
    bill P A J x t q α (contour θ y) B ≤
      (1+energy y)^6*frequencyFee (B:=B) P A x q α J (fitV k B H):=by
  have ht:=fit_radius_scaled θ y t bn hH th ts
  have d:∀j,pop J P j j=1:=fun j=>(gaussian_class_from_data P data).1 (J j) |>.2
  exact (bill_le P A J x t q α _ bn _ d ht small).trans
    (scale_fee P A J x q α _ _ (le_add_of_nonneg_right (sum_nonneg fun _ _=>sq_nonneg _)))
#print axioms scheduled_bill
end One.Refit
end EvenFit
end OrdinaryWildThreeHalves
