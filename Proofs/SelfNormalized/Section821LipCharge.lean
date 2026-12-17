import SelfNormalized.Section821LipCommon
import SelfNormalized.Section820GramStripHalf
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

variable {h l:ℕ} {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}

def freezeBill (P:ProbabilityMeasure (Vec p)) (H:Table p) (x:Rows h p):=
  1/logSize 1 p*(gramAbs P H x)^2

theorem freeze_neg (P:ProbabilityMeasure (Vec p)) (H:Table p) (x:Rows h p):
    freezeBill (law (negs p) P) H (rows (negs p) x) = freezeBill P H x:=by
  rw [freezeBill,freezeBill,neg_gram_abs]

theorem freeze_tilt [NeZero h] [NeZero n] [NeZero p] (bal:n≤3*h)
    (data:dataClass P M κ U) (mn:0≤M) {C:ℝ} {H:Table p}
    (mass:priceMass H ≤ C*(√(logSize 1 p))^3)
    {D hi a S:ℝ} (hp:0≤hi) (acap:|a| *hi≤S) (d1:1≤D) (cap:|a|≤S*√D/√n) (j:Fin p):
    Charge (tiltedRows P h a hi j) (freezeBill P H)
      (varC M S S*C^2 * (D*(logSize 1 p)^2/n)) := by
  have lp:0<logSize 1 p:=zero_lt_one.trans_le (logSize_ge_one 1 p)
  have g:=(gram_abs_tilt (n:=h) data H hp acap j).mul (one_div_pos.mpr lp).le
  refine ⟨g.meas,g.nn,g.int,g.est.trans ?_⟩
  have c:=pow_le_pow_left₀ (show 0≤priceMass H from gram_mass_nn H) mass 2
  rw [mul_pow,←pow_mul,mul_comm 3 2,pow_mul,sq_sqrt lp.le] at c
  have v:=var_le (L:=S) bal mn d1 cap
  have vn:0≤varC M S S:=by unfold varC;positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul v c (sq_nonneg _) (by positivity))
    (one_div_pos.mpr lp).le).trans_eq ?_
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  field_simp;ring

theorem freeze_half [NeZero p] [NeZero h] [NeZero n] (bal:n≤3*h)
    (data:dataClass P M κ U)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (eu:η<1/2) (central:curve A s∈Icc η (1-η)) (mn:0≤M) {C:ℝ} {H:Table p}
    (mass:priceMass H ≤ C*(√(logSize 1 p))^3):
    let D:=logSize n p
    let S:=gaussianSaddleCap (η/2)
    let K:=varC M S S*C^2
    Charge (sample P h) (freezeBill P H) (K*((logSize 1 p)^2/n)) ∧
    ∀j:Fin p,Charge (tiltedRows P h (s/√n) (1*√n/√D) j) (freezeBill P H) (K*rate n p^2):=by
  intro D S K
  have hp:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one _ _)
  have sn:0≤S:=sqrt_nonneg _
  constructor
  · have q:=freeze_tilt bal data mn mass (hi:=0) (a:=0) (S:=S)
      le_rfl (by simpa using sn) (le_refl 1) (by rw [abs_zero];positivity) (0:Fin p)
    simpa [tiltedRows] using q
  intro j
  have a:=Move.central_abs A ep central
  have l:|s|≤S*√(logSize 1 p):=gaussian_central_absolute P A data fac (by positivity:0<η/2)
    (by linarith:η/2<1) a
  have c1:|s/√n|≤S*√(logSize 1 p)/√n:=by
    rw [abs_div,abs_of_pos (sqrt_pos.mpr hp)]
    exact div_le_div_of_nonneg_right l (by positivity)
  have ld:logSize 1 p≤D:=by
    simp only [D,logSize,Nat.cast_one,log_one,add_zero]
    linarith only [log_nonneg (show 1≤(n:ℝ) by exact_mod_cast NeZero.pos n)]
  have c2:|s/√n| *(1*√n/√D)≤S:=by
    have c3:=c1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ld) sn) (sqrt_nonneg _))
    apply (mul_le_mul_of_nonneg_right c3 (by positivity:0≤1*√n/√D)).trans_eq
    field_simp
  have g:=freeze_tilt bal data mn mass (by positivity) c2 (logSize_ge_one 1 p) c1 j
  refine ⟨g.meas,g.nn,g.int,g.est.trans ?_⟩
  have kn:0≤K:=by unfold K varC;positivity
  apply mul_le_mul_of_nonneg_left _ kn
  rw [rate_sqrt_form,div_pow,mul_pow,sq_sqrt hp.le,sq_sqrt dp.le,mul_comm ((logSize n p)^2)]
  have ln:=zero_le_one.trans (logSize_ge_one 1 p)
  exact div_le_div_of_nonneg_right
    (mul_le_mul ld (pow_le_pow_left₀ ln ld 2) (sq_nonneg _) dp.le) hp.le

end OrdinaryWildThreeHalves.EvenFit
