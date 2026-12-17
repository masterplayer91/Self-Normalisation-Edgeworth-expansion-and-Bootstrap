import SelfNormalized.Section840ChooseBase
import SelfNormalized.Section840SignedDensity
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
set_option maxHeartbeats 5500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S:ℝ}


open Motion
theorem slot_integrable (data:dataClass P M κ U) (sc:Score P h L)
    (n:ℕ) (J:Fin k→Fin p) (s:ℝ) :
    (∀i j l,Integrable (thirdSlot n J i j l) (P:Measure (Vec p))) ∧
    (∀i j,Integrable (secondSlot n J s h i j) (P:Measure (Vec p))) :=by
  have a(i:Fin k)(x:Vec p):|x (J i)|≤size (pick J x):=by
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    exact single_le_sum (f:=fun j=>x (J j)^2) (fun _ _=>by positivity) (mem_univ i)
  have c:=(wallet_charge sc data J).int
  have t(i j l):Integrable (fun x:Vec p=>x (J i)*x (J j)*x (J l)) (P:Measure (Vec p)):=by
    refine c.mono' (show Measurable (fun x:Vec p=>x (J i)*x (J j)*x (J l)) by fun_prop).aestronglyMeasurable (ae_of_all _ fun x=>?_ )
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    have e:=mul_le_mul (mul_le_mul (a i x) (a j x) (abs_nonneg _) (sqrt_nonneg _))
      (a l x) (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    exact e.trans ((by ring : size (pick J x)*size (pick J x)*size (pick J x)=
      size (pick J x)^3).le.trans (wallet_bounds J h x).2.2.2)
  refine ⟨fun i j l=>(t i j l).div_const _,?_⟩
  intro i j
  have qi: Integrable (fun x:Vec p=>x (J i)^2) (P:Measure (Vec p)):=by
    by_contra no
    have ex:=(data.1 (J i)).2.1
    rw [integral_undef no] at ex
    norm_num at ex
  have b:=((memLp_two_iff_integrable_sq (measurable_pi_apply (J i)).aestronglyMeasurable).mpr
    qi).integrable one_le_two
  have u:Integrable (fun x:Vec p=>x (J i)*h x) (P:Measure (Vec p)):=by
    refine c.mono' ((measurable_pi_apply _).mul sc.meas).aestronglyMeasurable (ae_of_all _ fun x=>?_ )
    rw [Real.norm_eq_abs,abs_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (a i x) (abs_nonneg _)).trans (wallet_bounds ..).2.2.1
  have e:secondSlot n J s h i j = fun x=>
       (x (J i)*(s/2)+x (J i)*h x*√(logSize n p))/(√n*n)
       -x (J i)*x (J j)*x (J j)/(√n)^3*(s/2):=by
    funext x;unfold secondSlot;ring
  rw [e]
  exact (((b.mul_const _).add (u.mul_const _)).div_const _).sub (((t i j j).div_const _).mul_const _)


#print axioms slot_integrable
end OrdinaryWildThreeHalves.EvenFit.Signed
