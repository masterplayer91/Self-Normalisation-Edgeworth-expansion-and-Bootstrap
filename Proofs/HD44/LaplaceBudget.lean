import HD44.LaplaceBlock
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

open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Counts (Mat Sheet massCost table)
open Counts.SparseRank (KernelEstimate)
variable {V : ℝ} {e : Fin p → ℝ} {φ : Sheet p}
theorem width_small_uniform (dp : 0 < d₀) (T : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      ∀ q, Location n p q T → ∀ k, k ≤ order n p → blurWidth n p k q ≤ d₀ := by
  have t := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 100).const_mul ((2:ℝ)^100)
  rw [mul_zero] at t
  obtain ⟨W,hw⟩ := eventually_atTop.1
    (t.eventually (gt_mem_nhds (show 0 < d₀*(1/(2*(|T|+1))) by positivity)))
  refine ⟨exp (-max W 2)^4,by positivity,?_⟩
  intro n p hn hp rate q loc k kh
  obtain ⟨uw,u⟩ := max_le_iff.mp (cutoff_log rate).le
  obtain ⟨_,ku,_,eu⟩ := small_order u kh
  have qr := loc.sp
  have ql : 1/(2*(|T|+1)) ≤ q := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(|T|+1))).mpr
    have pp : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
    have z : exp (-(q^2)/2) ≤ T*q := by
      have z := loc.price
      rw [←mul_div_assoc] at z
      exact (le_mul_of_one_le_left (exp_pos _).le pp).trans ((div_le_iff₀ qr).mp z)
    have l := Real.add_one_le_exp (-(q^2)/2)
    rcases le_total q 1 with r|r
    · nlinarith [mul_le_mul_of_nonneg_left (le_abs_self T) qr.le]
    · nlinarith [abs_nonneg T]
  apply (div_le_iff₀ qr).mpr
  rw [←rate_eq]
  have e : eps n p^4 ≤ eps n p := pow_le_of_le_one eps_pos.le eu (by decide)
  have a : 2^100*(logInv n p)^100*eps n p < d₀*(1/(2*(|T|+1))) := by
    have h := hw _ uw
    rw [←mul_assoc,show exp (-logInv n p) = eps n p by
      rw [logInv,neg_neg,exp_log eps_pos]] at h
    exact h
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) ku 100)
    e (by positivity) (by positivity)).trans ?_
  rw [mul_pow]
  exact a.le.trans (mul_le_mul_of_nonneg_left ql dp.le)


def margin (T κ : ℝ) := |massCost T κ+5|+4

theorem exponential_charge (ine : I.Nonempty) :
    exp (-margin T κ*((I.card:ℝ)*Dsize n p)) ≤ exp (-blockExponent n p I.card T κ)/4 := by
  have h := one_le_mul_of_one_le_of_one_le
    (show 1 ≤ (I.card:ℝ) by exact_mod_cast ine.card_pos) (size_lb (n:=n) (p:=p))
  rw [←exp_log (by norm_num : (0:ℝ)<4),←exp_sub,exp_le_exp]
  unfold margin blockExponent
  linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    mul_le_mul_of_nonneg_right (le_abs_self (massCost T κ+5)) (zero_le_one.trans h)]

/-- Only the compact low-frequency integrals occur here. A tilt may depend
on the sign pattern and on the direction of the displacement. -/
def LowComparison (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ) (t : Vec p)
    (ν : ProbabilityMeasure ℝ) (F : Mat p) (q A T κ V : ℝ) (e : Vec p) (φ : Sheet p)
    (J L c₀ : ℝ) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    let b := blockExponent n p I.card T κ
    let w := blurWidth n p I.card q
    let σ := scaleB n p I.card J q
    let allowance := A^(2*I.card) * (V + ∑ j ∈ I,e j) * joint (table F q) I + exp (-b)/4
    ∃ θ₁ θ₂, Tilts n I L θ₁ ∧ Tilts n I L θ₂ ∧
      φ I - allowance ≤ absoluteLow Y l a θ₁ (fun j => t j + 2*w) ν σ c₀ ∧
      absoluteLow Y l a θ₂ (fun j => t j + -(2*w)) ν σ c₀ ≤ φ I + allowance

end Cubic
end Uniform
end HD44.Six
