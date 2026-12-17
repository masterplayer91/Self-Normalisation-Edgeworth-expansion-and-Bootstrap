import SelfNormalized.Section828Log
import SelfNormalized.Section828HighResult

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1500000
variable {n p m k i : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

def freqWindow (z:NumSpace p):ℝ:=(1+‖z‖)^2*∏j,1/(1+|z j|)
def freqSet (p:ℕ) (r:ℝ):Set (NumSpace p):={z|‖z‖≤r}
def freqVolume (p:ℕ):ℝ:=volume.real (Metric.closedBall (0:NumSpace p) 1)
def tailPower (p:ℕ):ℕ:=4*Module.finrank ℝ (NumSpace p)+4

theorem freqVolume_nn (p:ℕ):0≤freqVolume p:=measureReal_nonneg

theorem freq_meas (p:ℕ) (r:ℝ):MeasurableSet (freqSet p r):=
  measurableSet_le measurable_norm measurable_const

theorem freq_compact (p:ℕ) (r:ℝ):IsCompact (freqSet p r):=by
  simpa [Metric.closedBall,freqSet] using isCompact_closedBall (0:NumSpace p) r

theorem freq_mass (p:ℕ) (rn:0≤r):
    volume.real (freqSet p r) = r^Module.finrank ℝ (NumSpace p)*freqVolume p:=by
  have e:freqSet p r=Metric.closedBall (0:NumSpace p) r:=by
    ext; simp [freqSet,Metric.mem_closedBall]
  rw [e,Measure.addHaar_real_closedBall' volume _ rn];rfl

omit [NeZero p] in
theorem window_nn (z:NumSpace p):0≤freqWindow z:=by unfold freqWindow;positivity

theorem window_charge (p:ℕ) (rn:0≤r):
    IntegrableOn freqWindow (freqSet p r) volume ∧
    (∫z in freqSet p r,freqWindow z)≤logBoxCost p*(1+r)^4:=by
  have co:Continuous (freqWindow (p:=p)):=by
    apply Continuous.mul ((continuous_const.add continuous_norm).pow 2)
    apply continuous_finset_prod
    intro i _
    exact continuous_const.div (continuous_const.add (continuous_apply i).abs)
      (fun _=>by positivity)
  have i:=co.continuousOn.integrableOn_compact (μ:=volume) (freq_compact p r)
  refine ⟨i,le_trans ?_ (log_box_bound p rn)⟩
  rw [←integral_const_mul]
  apply integral_mono_ae i ((log_box_int p rn).const_mul _)
  filter_upwards [ae_restrict_mem (μ:=volume) (freq_meas p r)] with z hz
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hz) 2)
    (by positivity)

omit [NeZero p] in
theorem norm_first (z:NumSpace p):‖z‖^2≤firstEnergy (z,0):=by
  have nn:0≤firstEnergy (z,0):=by unfold firstEnergy;positivity
  rw [←Real.le_sqrt (norm_nonneg _) nn]
  apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
  intro j
  rw [Real.le_sqrt (norm_nonneg _) nn,Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f:=fun j=>(z j)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ j)

theorem window_radius (cn:0≤c) (large:(2*c)^2≤(n:ℝ)):
    c*log n≤(n:ℝ) ∧
    (1+√(c*log n))^4 ≤ (2*(1+c))^2*(1+log n)^2:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have ln:=log_natCast_nonneg n
  have h:=Real.log_le_sub_one_of_pos (sqrt_pos_of_pos np)
  rw [Real.log_sqrt np.le] at h
  have r:= (Real.le_sqrt (by positivity) np.le).mpr large
  constructor
  · have d:log n≤2*√(n:ℝ):=by linarith
    nlinarith only [mul_le_mul_of_nonneg_left d cn,
      mul_le_mul_of_nonneg_right r (sqrt_nonneg n),sq_sqrt np.le]
  · have non:0≤c*log n:=by positivity
    have l:(1+√(c*log n))^2 ≤ 2*(1+c)*(1+log n):=by
      nlinarith only [sq_nonneg (1-√(c*log n)),sq_sqrt non,cn,ln]
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,←mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) l _

#print axioms window_charge
#print axioms window_radius

end SelfNormalized.TwoRunBounds.Pop
end
