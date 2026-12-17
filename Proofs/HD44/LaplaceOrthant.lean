import HD44.FittedOrthants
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

open GaussianPair (dens0 density N)
open Counts.SparseRank (kernelBlock tailKernel tailKernel_eq)

variable {d₀ : ℝ} {b t : Vec p}

def posWave (I : Finset (Fin p)) (θ : Vec p) (v x : I → ℝ) :=
  ∏ j : I,Complex.exp (-(pair (θ j) (v j)) * (x j:ℂ))

def posWeight (I : Finset (Fin p)) (θ t : Vec p) (v : I → ℝ) :=
  ∏ j : I,Complex.exp (-(pair (θ j) (v j)) * (t j:ℂ)) / pair (θ j) (v j)

def atten (I : Finset (Fin p)) (θ : Vec p) (x : I → ℝ) :=
  ∏ j : I,exp (-(θ j)*x j)

theorem abs_posWave (I : Finset (Fin p)) (θ : Vec p) (v x : I → ℝ) :
    ‖posWave I θ v x‖ = atten I θ x := by
  rw [posWave,norm_prod]
  apply prod_congr rfl
  intro j _
  simp [pair,Complex.norm_exp]

theorem posWeight_meas (I : Finset (Fin p)) (θ t : Vec p) :
    Measurable (posWeight I θ t) := by
  unfold posWeight pair
  fun_prop

theorem posWeight_norm (hp : ∀ j ∈ I, 1 ≤ θ j) (tn : ∀ j ∈ I, 0 ≤ t j) (v : I → ℝ) :
    ‖posWeight I θ t v‖ ≤ 1 := by
  rw [posWeight,norm_prod]
  apply prod_le_one (fun j _ => norm_nonneg _)
  intro j _
  have h := hp j j.property
  have low : 1 ≤ ‖pair (θ j) (v j)‖ :=
    le_trans (by simpa [pair] using (h.trans (le_abs_self _)) : 1 ≤ |(pair (θ j) (v j)).re|)
      (Complex.abs_re_le_norm _)
  rw [norm_div,div_le_iff₀ (zero_lt_one.trans_le low),one_mul]
  apply le_trans _ low
  rw [Complex.norm_exp,Real.exp_le_one_iff]
  simpa [pair] using mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (zero_le_one.trans h)) (tn j j.property)

theorem atten_int (hp : ∀ j ∈ I, 1 ≤ θ j) (t : Vec p) :
    IntegrableOn (atten I θ) (orthant I t) := by
  let f := fun j : I => (Set.Ioi (t j)).indicator (fun x : ℝ => exp (-(θ j)*x))
  have h (j : I) : Integrable (f j) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos (zero_lt_one.trans_le (hp j j.property))) _)
  rw [←integrable_indicator_iff (orthant_meas I t)]
  have eq : (orthant I t).indicator (atten I θ) = fun x : I → ℝ => ∏ j,f j (x j) := by
    funext x
    by_cases b : x ∈ orthant I t
    · rw [Set.indicator_of_mem b]
      apply prod_congr rfl
      intro j _
      symm
      exact Set.indicator_of_mem (show x j ∈ Set.Ioi (t j) from b j) _
    · rw [Set.indicator_of_not_mem b]
      change ¬∀ j : I,t j < x j at b
      obtain ⟨j,hj⟩ := not_forall.mp b
      symm
      exact prod_eq_zero (mem_univ j) (by simp [f,hj])
  rw [eq]
  exact Integrable.fintype_prod h

theorem wave_value (hp : ∀ j ∈ I, 1 ≤ θ j) (t : Vec p) (v : I → ℝ) :
    (∫ x in orthant I t, posWave I θ v x) = posWeight I θ t v := by
  let f := fun j : I => (Set.Ioi (t j)).indicator
    (fun x : ℝ => Complex.exp (-(pair (θ j) (v j)) * (x:ℂ)))
  have eq : (orthant I t).indicator (posWave I θ v) = fun x : I → ℝ => ∏ j,f j (x j) := by
    funext x
    by_cases b : x ∈ orthant I t
    · rw [Set.indicator_of_mem b]
      apply prod_congr rfl
      intro j _
      symm
      exact Set.indicator_of_mem (show x j ∈ Set.Ioi (t j) from b j) _
    · rw [Set.indicator_of_not_mem b]
      change ¬∀ j : I,t j < x j at b
      obtain ⟨j,hj⟩ := not_forall.mp b
      symm
      exact prod_eq_zero (mem_univ j) (by simp [f,hj])
  rw [←integral_indicator (orthant_meas I t),eq,integral_fintype_prod_eq_prod I f]
  apply prod_congr rfl
  intro j _
  have e : (-(pair (θ j) (v j))).re < 0 := by
    simpa [pair] using zero_lt_one.trans_le (hp j j.property)
  unfold f
  rw [integral_indicator measurableSet_Ioi,integral_exp_mul_complex_Ioi e,neg_div_neg_eq]

end Cubic
end Uniform
end HD44.Six
