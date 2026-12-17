import SelfNormalized.Section822RankRoot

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



open Trilinear (weightedError weighted_charge weightedBase weighted_distance centeringPrice)

def cubeEnergy (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (r κ U L η:ℝ) (x:Rows n p) (w:Vec n):=
  cubeScale κ U L η^2*logSize n p^3*jointCube P A r x w +
    weightedError A κ U L r x w

def coreCost (κ U L η M B T:ℝ):=
  cubeScale κ U L η^2*jointPrice U η M T + centeringPrice κ U L η M B

theorem cube_energy_charge [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (wt:weightClass ν B) (kp:0<κ) (up:0<U)
    (ep:0<η) (mn:0≤M) (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) {T:ℝ} (tn:0≤T)
    (j:∀i j l, Charge ((sample P n).prod (sample ν n))
      (fun z=>cubeEntry P (resample z.1 z.2) i j l) (T/n)) (L:ℝ):
    Charge ((sample P n).prod (sample ν n))
      (fun z=>cubeEnergy P A r κ U L η z.1 z.2) (coreCost κ U L η M B T*(logSize n p^3/n)):=by
  have d1:=logSize_ge_one n p
  have a:=(joint_cube_charge data up ep mn A fac cent tn j).mul
    (show 0≤cubeScale κ U L η^2*logSize n p^3 by positivity)
  have b:=Trilinear.weighted_charge (n:=n) wt data kp up mn ep A fac cent L
  have c:=a.add b
  have cn:0≤centeringPrice κ U L η M B:=by
    have :=Trilinear.price_nn kp U L
    unfold centeringPrice sumBudget;positivity
  have f:√(logSize n p)≤logSize n p:=Real.sqrt_le_iff.mpr
    ⟨zero_le_one.trans d1,by nlinarith⟩
  refine ⟨c.meas,c.nn,c.int,c.est.trans ?_⟩
  rw [coreCost,add_mul]
  exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sqrt_nonneg _) f 3) (Nat.cast_nonneg _)) cn)

theorem cube_energy_bound [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (tu:|t|≤L*√(logSize n p)) (rt:r≤t)
    (qu:|q|≤L*√(logSize n p)) (rq:r≤q) (ru:rate n p≤1) (x:Rows n p) (w:Vec n)
    (small:cubeEnergy P A r κ U L η x w ≤ 1):
    |randomBase P A x t-gaussianMaxCDF A t|≤2*√(cubeEnergy P A r κ U L η x w) ∧
    |weightedBase P A x w q-gaussianMaxCDF A q|≤2*√(cubeEnergy P A r κ U L η x w):=by
  let R:=jointCube P A r x w
  let E:=cubeEnergy P A r κ U L η x w
  let S:=cubeScale κ U L η
  have s1:1≤S:=cube_scale_one kp U L η
  have d1:=logSize_ge_one n p
  have dn:=zero_le_one.trans d1
  have f:=weighted_distance data kp up A fac qu (radius_nonneg A ep cent) rq x w
  have wn:0≤weightedError A κ U L r x w:=(abs_nonneg _).trans f
  have n0:0≤1/(n:ℝ):=by positivity
  have v:=cube_bill_nn P A r x
  have wv:=cube_bill_nn P A r (resample x w)
  have rn:1/(n:ℝ)≤R:=by unfold R jointCube;linarith only [v,wv]
  have rp:=n0.trans rn
  have rt₀:R≤E:=by
    refine (le_mul_of_one_le_left rp (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ s1) (one_le_pow₀ d1))).trans (le_add_of_nonneg_right wn)
  have en:=rp.trans rt₀
  have r1:=rt₀.trans small
  have u:S*√(logSize n p)^3*√R≤√E:=by
    rw [Real.le_sqrt (by positivity) en,mul_pow,mul_pow,←pow_mul,mul_comm 3,pow_mul,
      sq_sqrt dn,sq_sqrt rp]
    exact le_add_of_nonneg_right wn
  have z:weightedError A κ U L r x w≤√E:=by
    have t:0≤S^2*logSize n p^3*R:=by positivity
    apply le_trans (show weightedError A κ U L r x w≤E from le_add_of_nonneg_left t)
    have e1:E≤1:=small
    exact (Real.le_sqrt en en).mpr (by nlinarith only [en,e1])
  have a:=(random_approx data kp up ep A fac cent tu rt ru x rn r1
    (by unfold R jointCube;linarith only [wv,n0])).trans u
  have b:=(random_approx data kp up ep A fac cent qu rq ru (resample x w) rn r1
    (by unfold R jointCube;linarith only [v,n0])).trans u
  rw [abs_sub_comm] at f
  change _≤2*√E ∧ _≤2*√E
  rw [two_mul]
  exact ⟨a.trans (le_add_of_nonneg_right (sqrt_nonneg _)),(abs_sub_le ..).trans
    (add_le_add (f.trans z) b)⟩

end OrdinaryWildThreeHalves.EvenFit.One
