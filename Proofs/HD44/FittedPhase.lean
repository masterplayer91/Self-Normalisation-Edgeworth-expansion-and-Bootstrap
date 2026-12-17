import HD44.ScatterInteraction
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

variable {a : Tensor ι n} {b : Base ι} {S : Finset (Fin n)} {r t : ι → ℝ}
  {u v : Vec n} {z : Pick n} {i : Fin n}

def active (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n)) (r t : ι → ℝ)
    (u v : Vec n) :=
  Complex.exp (pair (poly r (slots a b S v))
    ((∑ i ∈ S, u i * v i) + poly t (slots a b S v)))

def multiplier (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n)) (r t : ι → ℝ)
    (u : Vec n) :=
  integrand (activeWave S (phaseCoeff a b S t u)) (interaction a b S r t) univ (fun _ => 1)

theorem row_product (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n))
    (t : ι → ℝ) (u v : Vec n) :
    (∏ i, activeWave S (phaseCoeff a b S t u) i (v i)) =
    Complex.exp (((∑ i ∈ S, (u i*v i + oneRow a b S t i (v i)) : ℝ):ℂ)*Complex.I) := by
  rw [Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  simp [activeWave,phase_exact,← prod_filter]

theorem aggregate (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n))
    (r t : ι → ℝ) (e : ∀ i, |v i| ≤ 4) :
    ∑ j, interaction a b S r t j v =
      pair (poly r (slots a b S v)) (∑ j, cross a b S t j v) := by
  rw [expand]
  simp only [interaction,pair,val,clip_id e,sum_add_distrib,← sum_mul,Complex.ofReal_sum]

theorem factor_exact (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n))
    (r t : ι → ℝ) (u : Vec n) (e : ∀ i, |v i| ≤ 4) :
    active a b S r t u v =
      Complex.exp ((frozen a b t : ℂ)*Complex.I) * multiplier a b S r t u v := by
  rw [active,multiplier,integrand,mul_one,row_product,aggregate a b S r t e,
    ← Complex.exp_add,← Complex.exp_add,split_poly a b S t]
  rw [sum_add_distrib]
  unfold pair
  push_cast
  ring_nf

theorem integral_eq (hw : Weight ν) (hv : ν = W₁ ∨ ν = W₂) (α : Vec n)
    (a : Tensor ι n) (b : Base ι) (S : Finset (Fin n)) (r t : ι → ℝ) (u : Vec n) :
    ‖∫ v, active a b S r t u v ∂indRows (fun i => tiltedW ν hw (α i))‖ =
    ‖∫ v, multiplier a b S r t u v ∂indRows (fun i => tiltedW ν hw (α i))‖ := by
  have eq := integral_congr_ae ((supported hw hv α).mono fun v e => factor_exact a b S r t u e)
  rw [eq,integral_const_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

end Cubic
end Uniform
end HD44.Six
