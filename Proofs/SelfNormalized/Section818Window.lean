import SelfNormalized.Section818Nonlinear
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open Scatter

theorem actual_id [NeZero p] (x:Rows n p) (ν:ProbabilityMeasure ℝ) (t:ℝ):
    actual ν x t=wildCDF ν t x:=by
  change _=(sample ν n).real {w|maximum .absolute (resample x w) ≤ t}
  unfold actual
  congr 1
  ext w
  exact (maximum_le_iff .absolute (resample x w) t).symm

theorem retained_id [NeZero p] (x:Rows n p) (ν:ProbabilityMeasure ℝ) (c:ℝ) {t:ℝ} (tn:0≤t):
    retained ν c x t=wildCDF ν t (screen c x):=by
  change _=(sample ν n).real {w|maximum .absolute (resample (screen c x) w) ≤ t}
  unfold retained
  congr 1
  ext w
  simp only [mem_setOf_eq,screened_event x w tn,mem_keep]

def windowCap (κ η:ℝ):=
  let G:=gaussianSaddleCap (η/2/2)
  1+G+√(2*(((1/κ)/κ)*G^2+1))

theorem windowCap_one (κ η:ℝ):1≤windowCap κ η:=by
  exact le_trans (le_add_of_nonneg_right (sqrt_nonneg _)) (le_add_of_nonneg_right (sqrt_nonneg _))

theorem window_bound [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)} {η:ℝ}
    {A:Matrix (Fin p) (Fin p) ℝ} (data:dataClass P M κ U)
    (fac:∀i j,(∑ b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (kp:0<κ) (ep:0<η) (eu:η<1/2) (tc:curve A t∈Icc (η/2) (1-η/2)) :
    let L:=windowCap κ η
    1 ≤ L*√(logSize n p) ∧ |t| ≤ L*√(logSize n p) ∧
      2 * (((1/κ)/κ)*t^2+1) ≤ (L*√(logSize n p))^2 :=by
  intro L
  let G:=gaussianSaddleCap (η/2/2)
  let D:=logSize n p
  have bound:|t|≤G*√D:=gaussian_central_absolute P A data fac
    (half_pos (half_pos ep)) (by linarith) (Move.central_abs A (half_pos ep) tc)
  have sl:=logSize_ge_one n p
  have sl':1≤√D:=by simpa only [sqrt_one] using sqrt_le_sqrt sl
  have gn:0≤G:=sqrt_nonneg _
  have gl:G≤L:=le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (sqrt_nonneg _))
  refine ⟨one_le_mul_of_one_le_of_one_le (windowCap_one ..) sl',
    bound.trans (mul_le_mul_of_nonneg_right gl (sqrt_nonneg _)),?_⟩
  have u:=pow_le_pow_left₀ (abs_nonneg t) bound 2
  rw [sq_abs,mul_pow,sq_sqrt (zero_le_one.trans sl)] at u
  let V:=2*(((1/κ)/κ)*G^2+1)
  have vn:0≤V:=by unfold V;positivity
  have vl:√V≤L:=le_add_of_nonneg_left (by positivity:0≤1+G)
  have u':=pow_le_pow_left₀ (sqrt_nonneg V) vl 2
  rw [sq_sqrt vn] at u'
  rw [mul_pow,sq_sqrt (zero_le_one.trans sl)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right u' (zero_le_one.trans sl))
  unfold V
  linarith only [sl,mul_le_mul_of_nonneg_left u (by positivity:0≤(1/κ)/κ)]

end OrdinaryWildThreeHalves.EvenFit
