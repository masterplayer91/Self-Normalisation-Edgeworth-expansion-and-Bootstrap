import SelfNormalized.Section817FitOrthant
import SelfNormalized.Section811Noise

/-! Strip control for the actual sign-averaged fitted tangent law and
removal of the smoothing noise without imposing a density on the fitted rows. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Section811
open SelfNormalized.GaussianOrthant (orthant)

def fitProb (ν : ProbabilityMeasure ℝ) (n : ℕ) := ((2:ℝ≥0∞)⁻¹) • fitPair ν n

instance fitProb_prob (ν : ProbabilityMeasure ℝ) (n : ℕ) :
    IsProbabilityMeasure (fitProb ν n) := by
  have h (s : ℝ) : fitSignLaw ν n s Set.univ = 1 := by
    rw [fitSignLaw, Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  constructor
  simp only [fitProb,Measure.smul_apply,fitPair,Measure.add_apply,h, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem fitProb_smooth (ν : ProbabilityMeasure ℝ) (J : Fin k → Fin p)
    (x : Rows n p) (t : ℝ) (v : ℝ≥0) (q : Vec k) :
    (∫ y in orthant q, smDens (fitProb ν n) (fun _ => 1) (fitTrial J x t) v y) =
      fitOrthant ν J x t v q := by
  unfold fitOrthant smDens fitProb
  congr 1
  funext y
  simp only [one_mul,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    smul_eq_mul,integral_const_mul,one_div]

def fitAxis (j : Fin k) (u : ℝ) : Vec k := fun l => if l=j then u else 0

theorem fit_characteristic (wgt : weightClass ν B) (J : Fin k → Fin p)
    (x : Rows n p) (t : ℝ) (j : Fin k) (u : ℝ) :
    charFun ((fitProb ν n).map (fun w => fitTrial J x t w j)) u =
      tangentCF ν (contour 0 (fitAxis j u)) t J x := by
  have h := fit_trial_cont J x t
  have hm : Measurable (fun w => fitTrial J x t w j) :=
    (measurable_pi_apply j).comp h.measurable
  rw [charFun_apply_real, integral_map hm.aemeasurable (by apply Continuous.aestronglyMeasurable; fun_prop),
    ←fit_pair_transform wgt J x t (contour 0 (fitAxis j u))]
  unfold fitProb
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,←integral_smul]
  apply integral_congr_ae
  filter_upwards with w
  simp [contour,fitAxis,waveArgument,apply_ite Complex.ofReal,mul_ite,ite_mul,Complex.real_smul,one_div]
  ring_nf

theorem fit_damping {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (kp : 0 < κ) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k ↪ Fin p) (x : Rows n p) (t : ℝ) {I : Finset (Fin n)} {T : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (ts : |t| ≤ T/2) (j : Fin k) (u : ℝ) :
    ‖charFun ((fitProb ν n).map (fun w => fitTrial J x t w j)) u‖ ≤
      exp (-(fitDecay c κ)*min (u^2) (T^2)) := by
  let y := fitAxis j u
  have zero : energy (0 : Vec k) ≤ (T/2)^2 := by simp [energy,sq_nonneg]
  have hh := fourier_envelope data wgt kp cp gap J x 0 y t g tp zero ts
  have a0 : contour (0 : Vec k) 0 = 0 := by ext; simp [contour,waveArgument]
  have mm : mass ν 0 t (pop J P) J x = 1 := by
    simp [mass,a0,realScale,zRow,dRow,linearWave,quadraticWave,mag,mg,tilt,quad]
  have ee : energy y = u^2 := by simp [energy,y,fitAxis,ite_pow]
  rw [mm,one_mul,fade,ee] at hh
  rw [fit_characteristic wgt J x t j u,tangent_eq,norm_mul,correction_unit
    (by intro i;simp [contour,waveArgument]),one_mul]
  exact (wave_norm ..).trans ((le_max_left ..).trans
    (hh.trans_eq (by unfold fitDecay;rw [min_comm];congr 1;ring)))

def fitStripPrice (a T d : ℝ) :=
  exp (1/2) * ((√(2*π))⁻¹ * (d * √(π/a)) + exp (-a*T^2))

theorem fit_strip {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (kp : 0 < κ) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k ↪ Fin p) (x : Rows n p) (t : ℝ) {I : Finset (Fin n)} {T d : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (ts : |t| ≤ T/2) (j : Fin k) (s : ℝ) (dp : 0 < d) :
    (fitProb ν n).real {w | |fitTrial J x t w j - s| ≤ d} ≤ fitStripPrice (fitDecay c κ) T d := by
  have hm : Measurable (fun w => fitTrial J x t w j) :=
    (measurable_pi_apply j).comp (fit_trial_cont J x t).measurable
  letI : IsProbabilityMeasure ((fitProb ν n).map (fun w => fitTrial J x t w j)) :=
    isProbabilityMeasure_map hm.aemeasurable
  have e := SelfNormalized.WildFourier.interval_from_fourier_plateau _
    (fit_decay_pos cp kp) (fit_damping data wgt kp cp gap J x t g tp ts j) s d dp
  rw [map_measureReal_apply hm (by apply measurableSet_le <;> fun_prop)] at e
  exact e

def fitRawOrthant (ν : ProbabilityMeasure ℝ) (J : Fin k → Fin p) (x : Rows n p)
    (t : ℝ) (q : Vec k) := (fitProb ν n).real (fitTrial J x t ⁻¹' orthant q)

theorem fit_desmooth {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (kp : 0 < κ) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k ↪ Fin p) (x : Rows n p) (t : ℝ) {I : Finset (Fin n)} {T d : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (ts : |t| ≤ T/2) (q : Vec k) (dp : 0 < d) {v : ℝ≥0} (hv : v ≠ 0) :
    |fitRawOrthant ν J x t q - fitOrthant ν J x t v q| ≤
      √(k*fitStripPrice (fitDecay c κ) T d) + k*(v/d^2) := by
  have e := noise_removal (fitProb ν n) (fun _ => 1) measurable_const (memLp_const 1)
    (fitTrial J x t) (fit_trial_cont J x t).measurable hv q dp
  rw [fitProb_smooth,setIntegral_const,smul_eq_mul,mul_one] at e
  simp only [one_pow, integral_const, measureReal_univ_eq_one, smul_eq_mul, mul_one,
    Real.sqrt_one, one_mul] at e
  refine e.trans (add_le_add_right (sqrt_le_sqrt ?_) _)
  simpa using sum_le_sum (s:=univ) (fun j _ =>
    fit_strip data wgt kp cp gap J x t g tp ts j (q j) dp)

end OrdinaryWildThreeHalves.EvenFit
end
