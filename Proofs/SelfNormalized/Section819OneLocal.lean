import SelfNormalized.Section819OneProduct
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

def oneWave (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :=
  ∏i,tangentWildFactor ν (zRow a J x i) (dRow a t J x i)

theorem local_one [NeZero n] (wgt:weightClass ν B)
    (bn:0≤B) (match3:Matches ν) (a:Fin k→ℂ) (t:ℝ) (R:Table k) (diag:∀j,R j j=1)
    (J:Fin k→Fin p) (x:Rows n p) {U:ℝ} (bound:(B+1)*tangentRadius a t≤U)
    (sm:total (raw J x - R) ≤ 1) :
    ‖oneWave ν a t J x - Complex.exp (∑i,core (zRow a J x i) (dRow a t J x i)) *
      (1+skewSum a t J x)‖ ≤ envelope ν a t R J x * (fourthCoef k U/n*blockFourth J x) ∧
    ‖skewSum a t J x‖^2 ≤ fourthCoef k U/n*blockFourth J x := by
  let z:=zRow a J x
  let d:=dRow a t J x
  let m:=fun i=>component ν (z i) (d i)
  let r:=fun i=>(B+1)*radius (z i) (d i)
  let y:=centeredDesign J x
  let H:=envelope ν a t R J x
  have c:scale ν a t J x ≤ H:=le_max_left _ _
  have nn:0≤H:=(scale_pos ν a t J x).le.trans c
  have hp:=fourth_nn k U
  have bp:=block_nn J x
  have fn:0≤fourthCoef k U/n*blockFourth J x:=by positivity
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
  have sc: (K+K^2*(∑i,r i^2))*(∑i,r i^4) ≤ fourthCoef k U/n*blockFourth J x := by
    have :=Kn
    exact (mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left s₂ (sq_nonneg _)) _) s₄
      (sum_nonneg fun _ _=>by positivity) (by positivity)).trans_eq (by unfold fourthCoef;ring)
  have p0:=product wgt bn match3 z d m
    (fun _=>(le_max_left _ _).trans (le_max_left _ _)) (fun _=>le_max_right _ _)
  have :=Kn
  exact ⟨p0.1.trans (mul_le_mul c sc (by positivity) nn),p0.2.trans sc⟩

theorem add_skew {H F D:ℝ} {u a g s w:ℂ} (ha:‖a‖ ≤ H) (hg:‖g‖ ≤ H)
    (hw:‖w-a*(1+s)‖ ≤ H*F) (hs:‖s‖^2 ≤ F)
    (he:‖a-g*(1+u)‖ ≤ H*(16*D)) (hu:‖u‖^2 ≤ D) :
    ‖w-g*(1+u+s)‖ ≤ H*(4*(F+16*D)):=by
  have nn:0≤H:=(norm_nonneg _).trans ha
  have dp:0≤D:=(sq_nonneg _).trans hu
  have fp:0≤F:=(sq_nonneg _).trans hs
  have e:‖(a-g)*s‖ ≤ H*(2*F+17*D):=by
    rw [norm_mul]
    by_cases b:‖s‖≤1
    · have sub: ‖a-g‖≤H*(16*D)+H*‖u‖ :=by
        rw [show a-g = a-g*(1+u)+g*u by ring]
        refine (norm_add_le ..).trans ?_
        rw [norm_mul];exact add_le_add he (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
      refine (mul_le_mul_of_nonneg_right sub (norm_nonneg s)).trans ?_
      rw [←mul_add,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ nn
      nlinarith only [b,dp,hu,hs,sq_nonneg (‖s‖-‖u‖),fp]
    · refine (mul_le_mul_of_nonneg_right ((norm_sub_le ..).trans (add_le_add ha hg))
        (norm_nonneg s)).trans ?_
      linarith only [mul_le_mul_of_nonneg_left
        (show 2*‖s‖ ≤ 2*F+17*D by nlinarith) nn]
  rw [show w-g*(1+u+s) = w-a*(1+s)+(a-g*(1+u))+(a-g)*s by ring]
  refine (norm_add_le ..).trans ((add_le_add_right (norm_add_le ..) _).trans ?_)
  linarith only [hw,he,e,mul_nonneg nn dp,mul_nonneg nn fp]

def oneApprox (a:Fin k→ℂ) (t:ℝ) (R:Table k) (J:Fin k→Fin p) (x:Rows n p) :=
  Complex.exp (quad a t R) * (1+quad a t (raw J x-R)+skewSum a t J x)

theorem expansion [NeZero n] (wgt:weightClass ν B)
    (bn:0≤B) (match3:Matches ν) (a:Fin k→ℂ) (t:ℝ) (R:Table k) (diag:∀j,R j j=1)
    (J:Fin k→Fin p) (x:Rows n p) {U:ℝ} (bound:(B+1)*tangentRadius a t≤U)
    (sm:total (raw J x - R) ≤ 1) :
    ‖oneWave ν a t J x - oneApprox a t R J x‖ ≤ envelope ν a t R J x * (4*width U R J x) := by
  have b:= (le_mul_of_one_le_left (rad_pos a t) (by linarith:1≤B+1)).trans bound
  obtain ⟨hw,hs⟩:=local_one wgt bn match3 a t R diag J x bound sm
  have ha:‖Complex.exp (∑i,core (zRow a J x i) (dRow a t J x i))‖≤envelope ν a t R J x:=
    (core_norm ν a t J x).trans (le_max_left _ _)
  have nn:0≤envelope ν a t R J x:=(norm_nonneg _).trans ha
  have sq:= (quad_sq a t (raw J x-R)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (rad_pos a t) b _) (total_nn _))
  have en:0≤energy (av J x):=sum_nonneg fun _ _=>sq_nonneg _
  refine (add_skew ha (le_max_right _ _) hw hs (gaussian_shift ν a t R J x b)
    (sq.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg U) en)))).trans ?_
  apply mul_le_mul_of_nonneg_left _ nn
  unfold width;linarith only [total_nn (raw J x-R)]

end OrdinaryWildThreeHalves.EvenFit.One
