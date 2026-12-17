import Wild45.Draw
import Wild45.Proposition45
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 320000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

open Finset
namespace Origin
structure Index where
  n : ℕ
  i : Fin n

def large := comap Index.n atTop
theorem dim : Tendsto Index.n large atTop := tendsto_comap
theorem np (p : Index) : 0 < (p.n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt p.i.isLt
theorem inv : Tendsto (fun p => (p.n:ℝ)⁻¹) large (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp dim).inv_tendsto_atTop
def coeff (p : Index) (j : Fin p.n) := if j=p.i then 0 else (√(p.n:ℝ))⁻¹
theorem power (p : Index) (k : ℕ) (kp : 0 < k) :
    (∑ j,coeff p j ^ k) = (p.n:ℝ)*((√(p.n:ℝ))⁻¹)^k - ((√(p.n:ℝ))⁻¹)^k := by
  have e (j : Fin p.n) : coeff p j ^ k = ((√(p.n:ℝ))⁻¹)^k -
      if j=p.i then ((√(p.n:ℝ))⁻¹)^k else 0 := by
    by_cases h : j=p.i <;> simp [coeff,h,kp.ne']
  simp_rw [e]
  simp [sum_sub_distrib]
theorem energy (p : Index) : varianceSum (coeff p) = 1 - (p.n:ℝ)⁻¹ := by
  rw [varianceSum,power p 2 (by decide),inv_pow,Real.sq_sqrt (by positivity),
    mul_inv_cancel₀ (np p).ne']
theorem quart (p : Index) : fourthSum (coeff p) = (1 - (p.n:ℝ)⁻¹)*(p.n:ℝ)⁻¹ := by
  rw [fourthSum,power p 4 (by decide),show 4=2*2 from rfl,pow_mul,inv_pow,Real.sq_sqrt (by positivity)]
  linear_combination (p.n:ℝ)⁻¹ * mul_inv_cancel₀ (np p).ne'

def data (u : ℝ) (p : Index) (z : Fin p.n → ℝ) : Design :=
  ⟨p.n,p.i,spike (amplitude u p.n) p.i z⟩
theorem mark (u : ℝ) (p : Index) (z : Fin p.n → ℝ) :
    (data u p z).marked = z p.i / √(p.n:ℝ) + u := by
  simp only [data,Design.marked,Design.z,spike,if_true,amplitude,add_div]
  rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (np p)).ne']
theorem regular (u : ℝ) (p : Index) (z : Fin p.n → ℝ) :
    (data u p z).coef = mixRow (coeff p) z := by
  funext j
  by_cases e : j=p.i <;> simp [data,Design.coef,Design.z,spike,coeff,mixRow,e,div_eq_mul_inv,mul_comm]


end Origin
end Wild45
