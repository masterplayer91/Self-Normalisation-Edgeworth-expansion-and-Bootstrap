import HD44.TiltedProduct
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

def realScore (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ : Vec p) (w : Vec n) := exp (∑ j,θ j * faceScore Y l a s w j)

theorem score_meas (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s : Vec p) (j : Fin p) : Measurable (fun w => faceScore Y l a s w j) := by
  have mf := Counts.SparseRank.fit_meas Y j
  have mr := realized_meas Y l
  unfold faceScore poly
  fun_prop

theorem real_score_int (hv : ν = W₁ ∨ ν = W₂)
    (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ) (s θ : Vec p) :
    IntegrableOn (realScore Y l a s θ) (chart Y l 51) (sample ν n) := by
  let α := frequency Y (signDir s θ) 1
  let r := contract a θ 1 (√(Dsize n p))
  have hi := ((score_bd α).ex.int (sample ν n)).mul_const (withinCost 51 r)
  have m := score_meas Y l a s
  apply Integrable.mono' (hi.integrableOn (s:=chart Y l 51))
  · exact (Measurable.stronglyMeasurable (by unfold realScore;fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (chart_meas Y l 51),
    ae_restrict_of_ae (support_sample (n:=n) (law_bound hv))] with w h hw
  change ‖exp _‖ ≤ exp (tiltScore α w) * exp _
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),←exp_add,exp_le_exp]
  have e : ∑ j,θ j*faceScore Y l a s w j =
      tiltScore α w + poly r (realized Y l w) := by
    simpa only [α,r,tiltScore,Mill.total,lin,hw,one_mul] using contracted_score Y l a s θ 1 w
  rw [e]
  exact add_le_add le_rfl ((le_abs_self _).trans
    (bounded_poly (by norm_num : (0:ℝ) ≤ 51) (show within 51 (realized Y l w) from h) r))

def twoWaves (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ x : Vec p) (I : Finset (Fin p)) (σ : ℝ) (v : I → ℝ) (w : Vec n) :=
  prefactor I θ x σ v * inside I θ (faceScore Y l a s w) v

theorem swap_int (hv : ν = W₁ ∨ ν = W₂)
    (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ x : Vec p) (I : Finset (Fin p)) (σ : ℝ)
    (ig : Integrable (gau σ I)) :
    Integrable (Function.uncurry (twoWaves Y l a s θ x I σ))
      (volume.prod ((sample ν n).restrict (chart Y l 51))) := by
  let c := exp (-(∑ j,θ j*x j)+σ^2/2*(∑ j,θ j^2))
  have h := (ig.const_mul c).mul_prod (real_score_int hv Y l a s θ)
  have mp := pre_meas I θ x σ
  have m := score_meas Y l a s
  have e := extend_meas I
  apply Integrable.mono' h
  · exact (Measurable.stronglyMeasurable (by unfold Function.uncurry twoWaves inside pair; fun_prop)).aestronglyMeasurable
  filter_upwards with z
  rcases z with ⟨v,w⟩
  change ‖prefactor I θ x σ v * inside I θ (faceScore Y l a s w) v‖ ≤
    c * gau σ I v * realScore Y l a s θ w
  rw [norm_mul,prefactor,inside,Complex.norm_exp,Complex.norm_exp]
  simp only [pair,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  unfold c gau
  rw [←exp_add,exp_le_exp]
  linarith only [mul_nonneg (sq_nonneg σ) (sq_nonneg (len I v))]

end Cubic
end Uniform
end HD44.Six
