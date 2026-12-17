import SelfNormalized.Section840CoreWindow
import SelfNormalized.Section840CoreStrip
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open TwoSided Motion
open Calibration.Endpoints.Strip (projectedGap)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 5500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S:ℝ}


variable {x y Q r : ℝ} {f q j:ℂ}

theorem product_step (mm:1≤r*exp 1) (gg:‖Complex.exp q‖≤r)
    (qn:‖q‖≤Q) (jj:‖j‖≤y) (ff:‖f-(1+q+j)‖≤2*x) :
    ‖f-Complex.exp q*(1+j)‖ ≤ r*(exp 1*(2*x+17*Q^2+y^2)):=by
  have q0:0≤Q:=(norm_nonneg _).trans qn
  have y0:0≤y:=(norm_nonneg _).trans jj
  have r0:0≤r:=(norm_nonneg _).trans gg
  have g:‖Complex.exp q‖≤r*exp 1:=gg.trans (le_mul_of_one_le_right r0 (Real.one_le_exp (by norm_num)))
  have v:‖1-Complex.exp q‖≤r*exp 1*(2*Q):=by
    rw [norm_sub_rev]
    rcases le_total ‖q‖ 1 with h|h
    · exact (Complex.norm_exp_sub_one_le h).trans
        ((mul_le_mul_of_nonneg_left qn (by norm_num)).trans (le_mul_of_one_le_left (by positivity) mm))
    · refine (norm_sub_le ..).trans ?_
      rw [norm_one]
      linarith only [mm,g,le_mul_of_one_le_right (zero_le_one.trans mm) (h.trans qn)]
  rw [show f-Complex.exp q*(1+j)=f-(1+q+j)+(1+q-Complex.exp q)+(1-Complex.exp q)*j by ring]
  refine (norm_add_le ..).trans ((add_le_add_right (norm_add_le ..) _).trans ?_)
  rw [norm_mul]
  linarith only [ff,exp_base mm g qn,mul_le_mul v jj (norm_nonneg _)
    (show 0≤r*exp 1*(2*Q) by positivity),mul_nonneg (zero_le_one.trans mm) (sq_nonneg (Q-y)),
    le_mul_of_one_le_left ((norm_nonneg _).trans ff) mm]

theorem tilted_power [NeZero n] (mm:1≤r*exp 1) (fp:‖f‖≤r) (gg:‖Complex.exp q‖≤r)
    (qn:‖q‖≤Q) (jj:‖j‖≤y) (ff:‖f-(1+q+j)‖≤2*x) :
    ‖f^n-Complex.exp q^n*(1+n*j)‖≤
       r^n*(8*(packet n x (Q^2)+(n*(exp 1*y))^2)):=by
  have rn:0≤r:=(norm_nonneg _).trans fp
  have xn:0≤x:=by linarith only [(norm_nonneg _).trans ff]
  have yn:0≤y:=(norm_nonneg _).trans jj
  have on:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have e:=linear_product (fun _:Fin n=>f) (fun _=>Complex.exp q) (fun _=>j)
    (fun _=>r) (fun _=>exp 1*(2*x+17*Q^2+y^2)) (fun _=>y)
    (fun _=>fp) (fun _=>gg) (fun _=>by positivity) (fun _=>jj)
    (fun _=>product_step mm gg qn jj ff)
  simp only [prod_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg rn n))
  have en:=Real.one_le_exp (by norm_num:(0:ℝ)≤1)
  have u: (n:ℝ)*exp 1*y^2≤(n*(exp 1*y))^2:=by
    rw [←mul_assoc (n:ℝ) (exp 1) y,mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_mul_of_one_le_of_one_le on en)
      (by decide:2≠0)) (sq_nonneg y)
  have l: ((n:ℝ)*y)^2≤(n*(exp 1*y))^2:=pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left yn en) (by positivity)) _
  unfold packet
  linarith only [u,l,show 0≤(n:ℝ)*exp 1*x by positivity,
    show 0≤(n:ℝ)*exp 1*Q^2 by positivity,sq_nonneg ((n:ℝ)*(exp 1*y))]
#print axioms tilted_power
end OrdinaryWildThreeHalves.EvenFit.Signed
