import SelfNormalized.Section820NormResult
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

def shellConst (κ U : ℝ) := 2 * (1/κ+|log (sqrt (π/((1/U)/2)))|+1) + 1/κ
theorem shell_one (kp:0<κ) (U:ℝ) : 1 ≤ shellConst κ U := by
  unfold shellConst
  linarith [one_div_pos.mpr kp,abs_nonneg (log (sqrt (π/((1/U)/2))))]

def shellEvent (A : Fin k → Vec p) (s:ℝ) := fitFactor A ⁻¹' orthant (flatCut s)
theorem shell_meas (A : Fin k → Vec p) (s:ℝ) : MeasurableSet (shellEvent A s) :=
  (WildOrthantGeometry.orthant_meas _).preimage (by unfold fitFactor;fun_prop)
theorem shell_sub (A : Fin k → Vec p) (st:s≤t) : shellEvent A t ⊆ shellEvent A s :=
  fun _ h i=>st.trans (h i)

theorem shell_eq (A:Matrix (Fin k) (Fin p) ℝ) (R:Matrix (Fin k) (Fin k) ℝ)
    (fac:A*A.transpose=R) (pd:R.PosDef) (h:Vec p) (s:ℝ) :
    (∫w in shellEvent A s, likelihood h w ∂fitStd p) =
      gaussianOrthantMass (R⁻¹:Matrix (Fin k) (Fin k) ℝ) (flatCut s-fitFactor A h):=by
  rw [←gaussian_factor_precision A R fac pd,
    map_measureReal_apply (measurable_factor A) (WildOrthantGeometry.orthant_meas _)]
  refine (translated_mass h _ (shell_meas A s)).symm.trans ?_
  change (fitStd p).real _ = (fitStd p).real _
  congr 1
  ext w
  change (∀i,s≤fitFactor A (h+w) i) ↔ (∀i,s-fitFactor A h i≤fitFactor A w i)
  simp only [fitFactor,Pi.add_apply,mul_add,sum_add_distrib,sub_le_iff_le_add',add_comm]

def shellRate (k:ℕ) (κ U B : ℝ) := 2*(1+k)*shellConst κ U * B
theorem shell_ge (k:ℕ) (kp:0<κ) (U:ℝ) (hb:2≤B) : 1≤shellRate k κ U B :=by
  unfold shellRate
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp)) (shell_one kp U)) (by linarith)

theorem shell_mass (H : Matrix (Fin k) (Fin k) ℝ) (kp:0<κ) (up:0<U)
    (lo:∀z,(1/U)*energy z≤bil H z z) (hi:∀z,bil H z z≤(1/κ)*energy z)
    (hb:2≤B) (x:Vec k) (hx:∀i,|x i|≤B-1) {d:ℝ} (hd:0≤d):
    gaussianOrthantMass H x - gaussianOrthantMass H (x+flatCut d) ≤
      shellRate k κ U B*d*gaussianOrthantMass H x :=by
  have cp:=one_div_pos.mpr up
  have pos:=(gaussianMass_pos_one H cp lo x).1
  have c1:=shell_one kp U
  have bp:0<B:=by linarith
  have big (hu:1≤shellRate k κ U B*d) : gaussianOrthantMass H x - gaussianOrthantMass H (x+flatCut d) ≤
      shellRate k κ U B*d*gaussianOrthantMass H x :=
    (sub_le_self _ (gaussianMass_pos_one H cp lo _).1.le).trans
      (le_mul_of_one_le_left pos.le hu)
  by_cases sm:shellRate k κ U B*d≤1
  · have du:d≤1:= (le_mul_of_one_le_left hd (shell_ge k kp U hb)).trans sm
    have e:=WildOrthantGeometry.gaussian_orthant_relative_shift H cp
      (one_div_nonneg.mpr kp.le) lo hi x (flatCut d) (by linarith) hd hx
      (fun i=>le_of_eq (abs_of_nonneg hd)) (by linarith)
    have pr: (k:ℝ)*shellConst κ U*d*(1+(B-1)) ≤ (1+k)*shellConst κ U*B*d:=by
      rw [show 1+(B-1)=B by ring,mul_right_comm _ d]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) bp.le) hd
    unfold shellRate at sm ⊢
    have z:=e (by change (k:ℝ)*shellConst κ U*d*(1+(B-1))≤1;linarith only [pr,sm])
    refine (le_abs_self _).trans ?_
    rw [abs_sub_comm]
    exact z.trans (mul_le_mul_of_nonneg_right (by unfold shellConst at *;linarith only [pr]) pos.le)
  exact big (le_of_not_ge sm)

end OrdinaryWildThreeHalves.EvenFit
