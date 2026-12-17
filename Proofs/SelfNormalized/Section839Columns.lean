import SelfNormalized.Section838Coverage
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Trilinear (cubicResponse tensor skew_identity)
open WildOrthantGeometry (orthant)
open Response (Central Window Calibrated)
set_option maxHeartbeats 3000000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η β A C f l α R : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d : Fin p → ℝ}

def radius (C b:ℝ):= C*(√b+b)
theorem radius_nn (cn:0≤C) (bn:0≤b):0≤radius C b:=by unfold radius;positivity

def constants (B M A:ℝ) :=
  1 + 2*|productsCoef B M| + centerCoef B + 16*fourthFactor B +
    (1+B^4)^2*markCharge B A
theorem constants_bound (B M:ℝ) (an:0≤A):
    1 ≤ constants B M A ∧ 2*productsCoef B M≤constants B M A ∧
    centerCoef B≤constants B M A ∧ 16*fourthFactor B≤constants B M A ∧
    (1+B^4)^2*markCharge B A ≤ constants B M A:=by
  have c:0≤centerCoef B:=by unfold centerCoef;positivity
  have h:0≤fourthFactor B:=by unfold fourthFactor;positivity
  have t:0≤(1+B^4)^2*markCharge B A:=by unfold markCharge;positivity
  unfold constants
  have u:=abs_nonneg (productsCoef B M)
  have v:=le_abs_self (productsCoef B M)
  constructor <;> repeat' first | constructor | linarith only [t,h,c,u,v]

structure Columns (P:ProbabilityMeasure (Vec p)) (y:Rows n p) (D C:ℝ) (d:Vec p):Prop where
  dd : 1≤D
  co : 1≤C
  dn : ∀j,0≤d j
  mean : ∀j,D*(rawTotal y j/n)^2 ≤ C*d j
  cov : ∀i j,D^2*(crossTotal (centered y) i j/n-correl P i j)^2 ≤ C*max (d i) (d j)
  diag : ∀j,correl P j j=1
  pow4 : ∀j,D^3*(∑i,centeredDesign id y i j^4)≤C*d j

theorem centered_power [NeZero n] (fit:admissibleFit x y D B)
    (j:Fin p) (dd:1≤D) :
    D^3*(∑i,centeredDesign id y i j^4)≤16*fourthFactor B*colRisk D x j:=by
  have dp:=zero_lt_one.trans_le dd
  have eq (i:Fin n):centeredDesign id y i j=centered y i j/√n:=rfl
  simp_rw [eq,div_pow]
  rw [←sum_div,show (√n)^4=(n:ℝ)^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt (Nat.cast_nonneg _)],
      ←mul_div_assoc,mul_div_right_comm]
  have a:rowFourth (centered y) j≤16*fourthFactor B*rowFourth x j:=by
    rw [mul_assoc];exact (center_power y j).trans (mul_le_mul_of_nonneg_left (raw_four fit j) (by norm_num))
  have h:=mul_le_mul_of_nonneg_left a (show 0≤D^3/(n:ℝ)^2 by positivity)
  rw [mul_left_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity : 0≤D^3/n))
    (by unfold fourthFactor;positivity))

theorem columns [NeZero n] (law:dataClass P M κ U) (an:0≤A) (dd:1≤D)
    (ok:x∉originalBad M D) (fit:admissibleFit x y D B)
    (dom:∀j,colRisk D x j≤d j)
    (cov:∀i j,D^2*(crossTotal (centered y) i j/n-correl P i j)^2 ≤
      productsCoef B M*(colRisk D x i+colRisk D x j)):
    Columns P y D (constants B M A) d:=by
  obtain ⟨co,pr,me,po,_⟩:=constants_bound B M an
  have cn:=zero_le_one.trans co
  have rn(j):0≤colRisk D x j:=by have:=zero_lt_one.trans_le dd;unfold colRisk rowFourth;positivity
  refine ⟨dd,co,fun j=>(rn j).trans (dom j),fun j=>(mean_budget dd ok fit j).trans
      (mul_le_mul me (dom j) (rn j) cn),?_,fun j=>((gaussian_class_from_data P law).1 j).2,
      fun j=>(centered_power fit j dd).trans (mul_le_mul po (dom j) (rn j) cn)⟩
  intro i j
  have h : colRisk D x i+colRisk D x j ≤ 2*max (d i) (d j) :=
    (add_le_add ((dom i).trans (le_max_left _ _)) ((dom j).trans (le_max_right _ _))).trans_eq
      (two_mul _).symm
  linarith only [cov i j,mul_le_mul_of_nonneg_right pr (add_nonneg (rn i) (rn j)),
    mul_le_mul_of_nonneg_left h cn]
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
