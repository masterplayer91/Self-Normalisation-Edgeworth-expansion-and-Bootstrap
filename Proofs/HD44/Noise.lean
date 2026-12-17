import HD44.FitHigh
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable [NeZero n] [NeZero p]

open Wild45 (Weight)
variable {ν : ProbabilityMeasure ℝ} {x : Rows n p} {j k' : Fin p}

def noise (B r z : ℝ) := r*((core B z)^2-1)/(1+B^2)

theorem noise_bound (bp : 0 < B) (r z : ℝ) : |noise B r z| ≤ |r| := by
  rw [noise,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 1+B^2)]
  apply (div_le_iff₀ (by positivity : 0 < 1+B^2)).mpr
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have b := pow_le_pow_left₀ (abs_nonneg _) (cap_core bp.le z) 2
  rw [sq_abs] at b
  exact abs_le.mpr ⟨by nlinarith,by linarith⟩

theorem noise_bd (bp : 0 < B) (r : ℝ) : BD (noise B r) :=
  ⟨(measurable_const.mul (((core_meas B).pow_const 2).sub measurable_const)).div_const _,
    |r|,abs_nonneg _,noise_bound bp r⟩

theorem noise_mgf (wt : Weight ν) (bp : 0 < B) (bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ B)
    (ru : |r| ≤ 1) : Z (ν:Measure ℝ) (noise B r) ≤ exp (r^2) := by
  have t := noise_bd bp r
  have f : (∫ z, core B z^2 ∂(ν:Measure ℝ)) = 1 :=
    (integral_congr_ae ((support_id bn).mono (fun z hz => congrArg (·^2) hz))).trans wt.square
  have b : BD (core B) := ⟨core_meas B,B,bp.le,cap_core bp.le⟩
  have m : (∫ z,noise B r z ∂(ν:Measure ℝ)) = 0 := by
    unfold noise
    rw [integral_div,integral_const_mul,integral_sub (b.sq.int _) (integrable_const _),f]
    simp
  have i : Integrable (fun z => 1+noise B r z) (ν:Measure ℝ) :=
    (integrable_const (1:ℝ)).add (t.int _)
  have e (z) : exp (noise B r z) ≤ 1+noise B r z + r^2 := by
    refine (exp_small ((noise_bound bp r z).trans ru)).trans (add_le_add le_rfl ?_)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (noise_bound bp r z) 2
  apply le_trans (integral_mono (t.ex.int _) (i.add (integrable_const _)) e)
  simp only [Pi.add_apply,integral_add i (integrable_const _),integral_add (integrable_const _)
    (t.int _),m,integral_const,measureReal_univ_eq_one,one_smul]
  linarith [add_one_le_exp (r^2)]

def fluctuations (r w : Fin n → ℝ) := ∑ i,r i*((w i)^2-1)

theorem noise_tail (wt : Weight ν) (bp : 0 < B) (bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ B)
    {f : Fin n → ℝ} (ru : ∀ i, |f i| ≤ 1) (v : ∑ i, f i^2 ≤ a) (t : ℝ) :
    (sample ν n).real {w | (a+t)*(1+B^2) ≤ fluctuations f w} ≤ exp (-t) := by
  let Y := fun i => noise B (f i)
  have z : Z (indRows (rep n ν)) (total Y) ≤ exp a :=
    (prod_mgf (rep n ν) (c:=fun i => f i ^2) (Y:=Y)
      (fun i => noise_mgf wt bp bn (ru i))).trans (exp_le_exp.mpr v)
  have q := exponential_tail (rep n ν) (Y:=Y) (fun i => noise_bd bp _) z (a+t)
  rw [show a-(a+t) = -t by ring] at q
  refine (real_ae ?_).trans q
  filter_upwards [support_sample (n:=n) bn] with w hw
  intro hw'
  change a+t ≤ ∑ i, noise B (f i) (w i)
  simp only [noise,hw,←Finset.sum_div]
  exact (le_div_iff₀ (by positivity : 0 < 1+B^2)).mpr hw'

end Mill
end HD44.Six
