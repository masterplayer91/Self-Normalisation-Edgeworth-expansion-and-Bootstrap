import HD44.FittedInversion
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

open Counts.SparseRank (order order_bounds)
variable {F Z : ℝ}

open Counts.SparseRank (fitLinear)
variable {G c₀ H₁ U : ℝ} {θ s : Vec p} {l : Labels ι p} {a : Fin p → ι → ℝ}

open Counts.SparseRank (blurWidth blockExponent)
variable {σ : ℝ}

def normalDensity (σ d : ℝ) := GaussianPair.dens0 / σ * exp (-d^2/(2*σ^2))

def oneWave (σ a d v : ℝ) :=
  Complex.exp (pair (a*d + σ^2/2*(a^2-v^2)) (v*d+σ^2*(a*v)))

theorem real_normalizer (r : ℝ) (rp : 0 < r) :
    ((Real.pi:ℂ) / (r:ℂ)) ^ (1 / 2 : ℂ) = (√(Real.pi/r) : ℝ) := by
  have bp : (-(r:ℂ)).re < 0 := by simpa using rp
  have h := integral_cexp_quadratic bp 0 0
  simp only [zero_mul,add_zero,neg_neg,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero,
    Complex.exp_zero,mul_one] at h
  rw [←h,←integral_gaussian,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]

theorem one_wave_integral (sp : 0 < σ) (a d : ℝ) :
    (∫ v,oneWave σ a d v) = ((2*Real.pi*normalDensity σ d : ℝ) : ℂ) := by
  let r := σ^2/2
  let c := ((d+σ^2*a:ℝ):ℂ)*Complex.I
  let z := ((a*d+σ^2/2*a^2:ℝ):ℂ)
  have rp : 0 < r := by unfold r;positivity
  have bp : (-(r:ℂ)).re < 0 := by simpa using rp
  have eq : oneWave σ a d = fun v : ℝ =>
      Complex.exp (-(r:ℂ)*(v:ℂ)^2+c*v+z) := by
    funext v
    unfold oneWave pair r c z
    congr 1
    push_cast
    ring
  have val : z - c^2/(4 * -(r:ℂ)) = ((-d^2/(2*σ^2) : ℝ) : ℂ) := by
    unfold z c r
    rw [mul_pow,Complex.I_sq]
    push_cast
    have sn : (σ:ℂ) ≠ 0 := by exact_mod_cast sp.ne'
    field_simp
    ring
  rw [eq,integral_cexp_quadratic bp c z,neg_neg,real_normalizer r rp,val,←Complex.ofReal_exp,
    ←Complex.ofReal_mul]
  have den : √(Real.pi/r) = 2*Real.pi*GaussianPair.dens0/σ := by
    rw [show Real.pi/r = (2*Real.pi)/σ^2 by unfold r;ring,Real.sqrt_div (by positivity),
      Real.sqrt_sq sp.le,GaussianPair.dens0]
    have p := Real.pi_pos
    have h : 0 < √(2*Real.pi) := by positivity
    congr 1
    rw [←div_eq_mul_inv,eq_div_iff h.ne',←sq,Real.sq_sqrt (by positivity)]
  rw [den,normalDensity]
  congr 1
  ring

end Cubic
end Uniform
end HD44.Six
