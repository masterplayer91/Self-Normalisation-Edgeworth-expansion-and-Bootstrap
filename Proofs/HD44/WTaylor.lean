import HD44.WTaylorNoise
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Uniform.Cubic
open Wild45 (W₁ W₂ Weight phase phi)
open Correction
open Counts.SparseRank (noiseSlot order fitLinear)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {C G W M κ K L H c₀ g τ y : ℝ}
variable {P : RowLaw p} {θ d : Vec p} {I : Finset (Fin p)}
variable {ν : ProbabilityMeasure ℝ} {Y : Rows n p}
variable {ι : Type} [Fintype ι]


/-- Control every Taylor power in the finite approximation, even the
constant term and monomials of total degree at most three. -/
theorem uniform_allTaylor (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (hp : 1 ≤ H) (c₀ : ℝ) :
    ∃ W g : ℝ, 0 ≤ W ∧ 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      On d I → ∑ j,d j^2 = 1 →
    ∀ y : ℝ, |y| ≤ c₀*√(I.card:ℝ)*(√(Dsize n p))^3 →
    ∀ (ι : Type) [Fintype ι] (q : ι → ℕ), (∀ i,q i ≤ 3) →
    ∀ (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p) (N : ℕ),
      3*(N:ℝ) ≤ H*((I.card:ℝ)*Dsize n p) →
    ‖∫ w,mg Y θ d y w * expPartial N (polynomial Y z j w) ∂sample ν n‖ ≤
      exp (quadratic Y θ/2 - g*y^2 + kPrice M L*I.card + W*(∑ i,‖z i‖)) := by
  obtain ⟨g,gp,τ,tt,fitted⟩ := uniform_mixed mn kp kn ln hp c₀
  obtain ⟨τ',pp,h'⟩ := low_cut c₀ L
  have fp : 0 ≤ factorPrice H M K L := by
    have h := zero_lt_one.trans_le hp
    unfold factorPrice;positivity
  refine ⟨(1 + factorPrice H M K L)^3,g,by positivity,gp,min τ (min τ' (Mill.limit 1 M K)),
    lt_min tt (lt_min pp (Mill.limit_pos _ _ _ mn)),?_⟩
  intro n p hn hp' rate P Y std law des ν hv I ne io θ d ht tp hd unit y lo ι i1 q qs z j N len
  obtain ⟨r₁,r'⟩ := lt_min_iff.mp rate
  obtain ⟨r₂,r₃⟩ := lt_min_iff.mp r'
  have ord := (h' n p r₂ I ne io).2.2.1
  have reg := reg_of_limit mn zero_lt_one std r₃ des
  conv_lhs => simp only [expPartial,mul_sum,←mul_div_assoc]
  rw [integral_finset_sum _ (fun l _ => (power_word_int hv Y θ d y z j l).div_const _),
    exp_add]
  simp_rw [integral_div,power_word_avg hv]
  refine sum_all_words (N:=N) (w:=fun i => ‖z i‖) (C:=(1+factorPrice H M K L)^3)
    (G:=exp (quadratic Y θ/2 - g*y^2 + kPrice M L*I.card))
    (fun l f => (∏ i,z (f i))*∫ w,noiseBlock Y θ d y (place j f) w ∂sample ν n)
    (fun i => norm_nonneg (z i)) (exp_pos _).le (by positivity) ?_
  intro l lt f
  have ws := (word_size qs f).trans (Nat.mul_le_mul_left 3 lt.le)
  have bound : (Fintype.card (wordSlots q f):ℝ) ≤ H*((I.card:ℝ)*Dsize n p) :=
    le_trans (by exact_mod_cast ws : (Fintype.card (wordSlots q f):ℝ) ≤ 3*(N:ℝ)) len
  have hh := noise_all fitted r₁ hp reg std law hv ne io ord ht tp hd unit lo (place j f) bound
  have step : factorPrice H M K L ^ Fintype.card (wordSlots q f) ≤
      (1+factorPrice H M K L)^(3*l) :=
    (pow_le_pow_left₀ fp (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right fp) (word_size qs f))
  rw [norm_mul,norm_prod,←pow_mul,mul_comm (∏ i,‖z (f i)‖)]
  exact mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left step (exp_nonneg _)))
    (by positivity)

end HD44.Six.MarkLF
