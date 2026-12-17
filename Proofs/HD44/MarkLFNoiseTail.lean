import HD44.MarkLFNoiseProduct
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

variable {c₀ g τ : ℝ}

/-- Fourth and higher total degrees, recombining all choices of core and tail. -/
theorem noise_tail (fitted : Fitted M κ K L H c₀ g τ)
    (rate : goalRate n p < τ) (hp : 1 ≤ H)
    (reg : Regular P M Y) (std : standardRows P) (law : spectralBounds P κ K)
    (hv : ν = W₁ ∨ ν = W₂)
    (ne : I.Nonempty) (io : I.card ≤ order n p) (ord : (I.card:ℝ)^3 * eps n p ≤ 1)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (hd : On d I) (unit : ∑ j,d j^2 = 1)
    (lo : |y| ≤ c₀*√(I.card:ℝ)*(√(Dsize n p))^3)
    (j : ι → Fin p × Fin p) (deg : 4 ≤ Fintype.card ι)
    (len : (Fintype.card ι:ℝ) ≤ H*((I.card:ℝ)*Dsize n p)) :
    ‖∫ w,noiseBlock Y θ d y j w ∂sample ν n‖ ≤
      exp (quadratic Y θ/2 - g*y^2 + kPrice M L*I.card) *
      factorPrice H M K L ^ Fintype.card ι *
        ((I.card:ℝ)^4 * goalRate n p + (4+2*M)^2*labelFee Y j) := by
  obtain ⟨b,bp,bu,bc,ke,bd⟩ := maximum_cost reg ne ord j deg
  let u := quadratic Y θ/2 - g*y^2 + kPrice M L*I.card
  have a (S : Finset ι) :
      ‖∫ w,marked Y θ d y (choose j S) (choose j (univ \ S)) w ∂sample ν n‖ ≤
        exp u * ((exp (markPrice M K L)*H*b)^S.card * (exp 1*34*b)^(univ \ S).card) := by
    have le : (Fintype.card S:ℝ) ≤ H*((I.card:ℝ)*Dsize n p) := by
      rw [Fintype.card_coe]
      exact (Nat.cast_le.mpr (card_le_univ S)).trans len
    have h := fitted n p rate P Y std law reg.reg ν hv I ne io θ d ht tp hd unit y lo
      S ↥(univ \ S) le (choose j S) (choose j (univ \ S)) b bp
      (fun r => (bd r).1) (fun r => (bd r).2)
    rw [Fintype.card_coe,Fintype.card_coe,mul_assoc H] at h
    exact h.trans (mixed_power hp (mul_nonneg (Nat.cast_nonneg _) eps_pos.le) ke u _ _)
  simp_rw [all_splits]
  rw [integral_finset_sum _ (fun _ _ => marked_int hv _ _ _ _ _ _)]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun S _ => a S)).trans ?_)
  rw [power_sum]
  have fp : 0 ≤ factorPrice H M K L := by
    have h := zero_lt_one.trans_le hp
    unfold factorPrice;positivity
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one bp bu deg).trans bc) (by positivity)

theorem uniform_noise_tail (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (hp : 1 ≤ H) (c₀ : ℝ) :
    ∃ g : ℝ, 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      On d I → ∑ j,d j^2 = 1 →
    ∀ y : ℝ, |y| ≤ c₀*√(I.card:ℝ)*(√(Dsize n p))^3 →
    ∀ (ι : Type) [Fintype ι] (j : ι → Fin p × Fin p), 4 ≤ Fintype.card ι →
      (Fintype.card ι:ℝ) ≤ H*((I.card:ℝ)*Dsize n p) →
    ‖∫ w,noiseBlock Y θ d y j w ∂sample ν n‖ ≤
      exp (quadratic Y θ/2 - g*y^2 + kPrice M L*I.card) *
      factorPrice H M K L ^ Fintype.card ι *
        ((I.card:ℝ)^4 * goalRate n p + (4+2*M)^2*labelFee Y j) := by
  obtain ⟨g,gp,τ,tt,f⟩ := uniform_mixed mn kp kn ln hp c₀
  obtain ⟨τ',pp,h'⟩ := low_cut c₀ L
  refine ⟨g,gp,min τ (min τ' (Mill.limit 1 M K)),
    lt_min tt (lt_min pp (Mill.limit_pos _ _ _ mn)),?_⟩
  intro n p hn hp' rate P Y std law des ν hv I ne io θ d ht tp hd unit y lo ι i1 j deg len
  obtain ⟨r₁,r'⟩ := lt_min_iff.mp rate
  obtain ⟨r₂,r₃⟩ := lt_min_iff.mp r'
  have ord := (h' n p r₂ I ne io).2.2.1
  exact noise_tail f r₁ hp (reg_of_limit mn zero_lt_one std r₃ des) std law hv ne io ord ht tp hd
    unit lo j deg len

end HD44.Six.MarkLF
