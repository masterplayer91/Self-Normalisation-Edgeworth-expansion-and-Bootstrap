import SelfNormalized.Section822RankCubeLayer
import SelfNormalized.Section822OneEndpoint

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}



def cubeScale (κ U L η:ℝ):=
  1 + (Trilinear.price κ U L*(2*sumBudget U η (exp 7)+1)+terminalPrice U η)
theorem cube_scale_one (kp:0<κ) (U L η:ℝ):1≤cubeScale κ U L η:=by
  have :=Trilinear.price_nn kp U L
  unfold cubeScale terminalPrice sumBudget
  exact le_add_of_nonneg_right (by positivity)

theorem random_approx [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (tu:|t|≤L*√(logSize n p)) (rt:r≤t)
    (ru:rate n p≤1) (x:Rows n p) {R:ℝ} (rn:1/(n:ℝ)≤R) (r1:R≤1)
    (e:cubeBill P A r x ≤ R):
    |randomBase P A x t-gaussianMaxCDF A t| ≤
    cubeScale κ U L η * √(logSize n p)^3*√R:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have rp:0<R:=(show 0<1/(n:ℝ) by positivity).trans_le rn
  have pn:=Trilinear.price_nn kp U L
  have a:=random_base_scaled data kp up ep A fac cent tu rt x (sqrt_nonneg R)
    (sqrt_le_one.mpr r1)
  have b:=a.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) e)
    (by positivity))
  rw [sq_sqrt rp.le] at b
  have c:|randomBase P A x t-affinePartial (fun J=>upperIntersection A J t)
      (truncOrder (rate n p))| ≤
      Trilinear.price κ U L*(2*sumBudget U η (exp 7)+1)*√(logSize n p)^3*√R:=by
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr rp)
    refine b.trans_eq ?_
    rw [←mul_assoc,mul_comm (√R),mul_assoc _ (√R),←sq,sq_sqrt rp.le];ring
  have f:rate n p≤√(logSize n p)^3*√R:=by
    rw [←root_rate,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [Real.sqrt_div np.le,one_div] using sqrt_le_sqrt rn
  have z:=(partial_gaussian data up ep A fac cent rt ru).trans
    (mul_le_mul_of_nonneg_left f (show 0≤terminalPrice U η from exp_nonneg _))
  refine (abs_sub_le ..).trans ((add_le_add c z).trans ?_)
  unfold cubeScale
  have d:0≤√(logSize n p)^3*√R:=by positivity
  linarith only [d]

def jointCube (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (r:ℝ) (x:Rows n p) (w:Vec n):=
  1/(n:ℝ)+cubeBill P A r x + cubeBill P A r (resample x w)

def jointPrice (U η M T:ℝ):=
  1+sumBudget U η (exp 7)*(M+2*(1+34*M))+sumBudget U η (exp 7)*T

theorem cube_bill_nn (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (r:ℝ) (x:Rows n p):0≤cubeBill P A r x:=by
  apply sum_nonneg;intro J _
  refine mul_nonneg (mul_nonneg (weight_nn (exp_nonneg _) ..) (by positivity)) ?_
  apply sum_nonneg;intro i _
  apply sum_nonneg;intro j _
  apply sum_nonneg;intro l _
  unfold cubeEntry triBill blockFourth
  positivity

theorem joint_cube_charge [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (up:0<U) (ep:0<η) (mn:0≤M)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) {T:ℝ} (tn:0≤T)
    (j:∀i j l, Charge ((sample P n).prod (sample ν n))
      (fun z=>cubeEntry P (resample z.1 z.2) i j l) (T/n)):
    Charge ((sample P n).prod (sample ν n))
      (fun z=>jointCube P A r z.1 z.2) (jointPrice U η M T/n):=by
  have a:Charge (sample P n) (fun _=>1/(n:ℝ)) (1/(n:ℝ)):=
    ⟨measurable_const,fun _=>by positivity,integrable_const _,by simp⟩
  have b:=cube_total data up ep A fac cent (sample P n) (x:=id)
    (show 0≤(M+2*(1+34*M))/n by positivity) (cube_orig_charge data)
  have c:=cube_total data up ep A fac cent ((sample P n).prod (sample ν n))
    (x:=fun z=>resample z.1 z.2) (show 0≤T/n by positivity) j
  have d:=(lift_charge (sample ν n) (a.add b)).add c
  exact ⟨d.meas,d.nn,d.int,d.est.trans_eq (by unfold jointPrice;ring)⟩

end OrdinaryWildThreeHalves.EvenFit.One
