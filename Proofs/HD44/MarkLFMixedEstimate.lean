import HD44.MarkLFActual
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
open scoped Classical
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B : ℝ} {P : RowLaw p}
variable {E Ω ι ι' : Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

open Mill Uniform.Cubic
open Wild45 (W₁ W₂ Weight phase phi)
variable {ν : ProbabilityMeasure ℝ}

variable [Fintype ι] [Fintype ι']
variable {Z : Fin n → ℂ} {F : ι → Fin n → ℝ} {T : ι' → Fin n → ℝ}

open Correction
open Counts.SparseRank (noiseSlot order)
variable [NeZero n] [NeZero p] {Y : Rows n p} {I : Finset (Fin p)} {d θ : Vec p}
variable {m D y U G H : ℝ}
set_option linter.unusedSectionVars false

open Counts.SparseRank (fitLinear)

def quadratic (Y : Rows n p) (θ : Vec p) :=
  (∑ j,∑ k, θ j * gram (trim Y) j k * θ k)/n

theorem freq_quad (Y : Rows n p) (θ : Vec p) :
    ∑ i,freq Y θ 1 i^2 = quadratic Y θ := by
  simp only [freq,Uniform.Cubic.frequency,mul_pow,div_pow,one_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),←mul_sum,Uniform.Cubic.project_gram,quadratic]
  ring

theorem mixed_fit (hv : ν = W₁ ∨ ν = W₂) (hg : gap ν c)
    (reg : Regular P M Y) (law : spectralBounds P κ K)
    (kn : 0 ≤ K) (ne : I.Nonempty) (ht : On θ I) (ln : 0 ≤ L)
    (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (km : (I.card:ℝ) ≤ 2*logInv n p) (kd : (I.card:ℝ) ≤ Dsize n p)
    (ord : (I.card:ℝ)^3 * eps n p ≤ 1)
    (sm : (L+1)^2 * (I.card:ℝ)^2 * mu n p ≤ 1)
    (hd : On d I) (unit : ∑ j,d j^2 = 1)
    (room : ((I.card:ℝ)+1) * coreBound n p M * I.card ≤ mu n p * (κ/2*n))
    (small : y^2 * (I.card:ℝ)^2 ≤ n) (bu : 1 ≤ B) (fund : 4*(4+2*M) ≤ κ*B)
    (hp : 1 ≤ H) (len : (Fintype.card ι:ℝ) ≤ H*((I.card:ℝ)*Dsize n p))
    (j : ι → Fin p × Fin p) (t : ι' → Fin p × Fin p)
    (an : 0 ≤ A) (at1 : ∀ r,bigSquares Y (t r).1 ≤ A)
    (at2 : ∀ r,bigSquares Y (t r).2 ≤ A) :
    ‖∫ w,marked Y θ d y j t w ∂sample ν n‖ ≤
      exp (quadratic Y θ/2 - c*κ/(4*B)*y^2 + kPrice M L*I.card +
        markPrice M K L*Fintype.card ι + Fintype.card ι') *
      (H*I.card*eps n p)^Fintype.card ι * (34*A)^Fintype.card ι' := by
  have hw : Weight ν := by
    rcases hv with rfl|rfl
    · exact Wild45.weight1
    · exact Wild45.weight2
  have ta (r) : 17*(∑ i,|tailArr Y t r i|) ≤ 34*A := by
    linarith only [tail_sum reg t r,at1 r,at2 r]
  have h := mixed hw hv hg (phaseCoef Y θ d y)
    (radius_pos hp ne) (safe_marks Y j hp ne len) (by positivity : 0 ≤ 34*A) ta
  have e := normalize_all reg law kn ne ht ln tp km kd ord hp len j d y
  have f := pay_all reg law ne ht ln tp sm hg.1 hd unit room small bu fund
  rw [integral_congr_ae (marked_eq hv Y θ d y j t)]
  refine h.trans ?_
  rw [radius,one_div,inv_pow,div_inv_eq_mul,mul_right_comm]
  have ep := eps_pos (n:=n) (p:=p)
  have ht' := zero_lt_one.trans_le hp
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [exp_le_exp,←freq_quad]
  dsimp only at e
  rw [radius,one_div] at e
  linarith only [e,f]

end HD44.Six.MarkLF
