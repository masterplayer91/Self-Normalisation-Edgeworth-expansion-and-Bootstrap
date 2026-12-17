import SelfNormalized.Section821LipTangent
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {B M κ U s t r L V η:ℝ}
open SelfNormalized.WildCube (curve reference_level curve_mono)
open SelfNormalized.EmpiricalCube (factorRadius)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
open WildWinnerShift (likelihood translated_mass)

def layerDerivative (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s:ℝ) (J:Finset (Fin p)):=
  avg (fun o => (2:ℝ)^J.card*directionDerivative P A s J o)

def cubeDerivative (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ) (s:ℝ):=
  affinePartial (layerDerivative P A s) (p+1)

theorem layer_taylor [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (hb:2≤B) (hr:1+|r|≤B) (hs:|s|+2≤B)
    (ht:|t|+2≤B) (rs:r≤s) (rt:r≤t) (J:Finset (Fin p)):
    |weight A t 1 J - weight A s 1 J - layerDerivative P A s J*(t-s)| ≤
     weight A r (exp (fitShift κ U)) J *
      (1+J.card:ℝ)^2 * (radialConst κ U * B^2 * (t-s)^2):=by
  unfold weight layerDerivative avg
  rw [div_mul_eq_mul_div,←sub_div,←sub_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    abs_div,abs_of_pos (by positivity:0<(2:ℝ)^p)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_mul,sum_mul,sum_mul,←sum_sub_distrib,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro o _
  rw [mul_one,←mul_sub,mul_assoc,←mul_sub,abs_mul,abs_of_pos (by positivity:0<(2:ℝ)^J.card)]
  refine (mul_le_mul_of_nonneg_left (direction_taylor data kp up A fac hb hr hs ht rs rt J o)
    (by positivity:0≤(2:ℝ)^J.card)).trans_eq ?_
  rw [mul_pow];ring

theorem exact_curve (A:Matrix (Fin p) (Fin p) ℝ) (ht:0≤t) :
    curve A t=affinePartial (weight A t 1) (p+1):=by
  let R:=gaussMask A univ t
  have nn (J):0≤R J:=measureReal_nonneg
  have q:=affine_sieve R nn (intersection R) (Nat.succ_pos p)
  have emp:R ∅=curve A t:=by rw [TwoSided.cube_eq];exact mask_atom_empty _ _ _ _
  have top:(univ:Finset (Fin p)).powersetCard (p+1)=∅:=by
    apply card_eq_zero.mp
    rw [card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_eq_zero_of_lt (by omega)]
  have eq:intersection R=weight A t 1:=by
    funext J;rw [mask_gauss _ _ ht,if_pos (Finset.subset_univ _)]
  rw [emp,eq] at q
  simp only [sub_self,abs_zero,sum_const_zero,zero_add,affineLayer,top,sum_empty] at q
  exact sub_eq_zero.mp (abs_nonpos_iff.mp q)

theorem full_linear {a:ℝ} (f g h:Finset (Fin p)→ℝ) (m:ℕ):
    |affinePartial f m-affinePartial g m-affinePartial h m*a| ≤
      ∑J:Finset (Fin p),|f J-g J-h J*a|:=by
  let e:=fun J=>|f J-g J-h J*a|
  have q: (∑i∈range m, ∑J∈(univ:Finset (Fin p)).powersetCard i,e J)≤∑J,e J:=by
    have eq(i:ℕ):(univ:Finset (Fin p)).powersetCard i=
        (univ:Finset (Finset (Fin p))).filter (fun J=>J.card=i):=by ext J;simp
    simp_rw [eq];rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>abs_nonneg _)
  unfold affinePartial
  rw [sum_mul,←sum_sub_distrib,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans q)
  intro i _
  rw [←mul_sub,mul_assoc,←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  unfold affineLayer
  rw [sum_mul,←sum_sub_distrib,←sum_sub_distrib]
  exact abs_sum_le_sum_abs ..

theorem cube_taylor [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (cent:curve A r∈Icc η (1-η))
    (hb:2≤B) (hr:1+|r|≤B) (hs:|s|+2≤B)
    (ht:|t|+2≤B) (rs:r≤s) (rt:r≤t):
    |curve A t-curve A s-cubeDerivative P A s*(t-s)| ≤
      sumBudget U η (exp (fitShift κ U)) * (radialConst κ U * B^2 * (t-s)^2):=by
  have rn:=radius_nonneg A ep cent
  rw [exact_curve A (rn.trans rt),exact_curve A (rn.trans rs)]
  have rp:=radial_const_pos kp U
  refine (full_linear _ _ (layerDerivative P A s) (p+1)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (weight_bound data fac up ep (exp_pos (fitShift κ U)).le cent) (by positivity))
  rw [sum_mul]
  apply sum_le_sum;intro J _
  refine (layer_taylor data kp up A fac hb hr hs ht rs rt J).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp) (by decide)) (weight_nn (exp_pos _).le _ _ _)) (by positivity)

end OrdinaryWildThreeHalves.EvenFit
