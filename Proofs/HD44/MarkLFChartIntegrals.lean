import HD44.MarkLFChartOutside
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

variable {N : ℕ} {q : ι → ℕ} {w : Vec n}

theorem charge_int (Y : Rows n p) (θ : Vec p) : Integrable (charge Y θ) (sample ν n) :=
  (((BD.const 2).mul (score_bd (freq Y θ 1))).ex.int _).add (costPairs_int Y)

theorem charge_avg (reg : Regular P M Y) (hv : ν = W₁ ∨ ν = W₂)
    (law : spectralBounds P κ K) (ne : I.Nonempty) (ht : On θ I)
    (kn : 0 ≤ K) (ln : 0 ≤ L)
    (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (kd : (I.card:ℝ) ≤ Dsize n p) :
    ∫ w,charge Y θ w ∂sample ν n ≤
      exp ((64*(K+1)*L+9+2*M)*((I.card:ℝ)*Dsize n p)) := by
  have wt : Weight ν := by
    rcases hv with rfl|rfl
    · exact Wild45.weight1
    · exact Wild45.weight2
  have fe := (freq_energy reg law ht kd).trans
    (mul_le_mul_of_nonneg_left tp (by positivity))
  have h := bound_Z wt hv (fun i => 2*freq Y θ 1 i)
  rw [show 16*(∑ i,(2*freq Y θ 1 i)^2) = 64*tiltEnergy (Uniform.Cubic.frequency Y θ 1) by
    simp only [freq,tiltEnergy,mul_pow,←mul_sum];ring] at h
  unfold Mill.Z at h
  simp_rw [double_score] at h
  have it : Integrable (fun w => exp (2*tiltScore (freq Y θ 1) w)) (sample ν n) :=
    (((BD.const 2).mul (score_bd (freq Y θ 1))).ex.int _)
  unfold charge
  rw [integral_add it (costPairs_int _)]
  refine (add_le_add h (costPairs_avg wt hv reg.reg)).trans ?_
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have dx := size_lb (n:=n) (p:=p)
  have hd := le_mul_of_one_le_left (zero_le_one.trans dx) ku
  have db := dx.trans hd
  let x := (I.card:ℝ)*Dsize n p
  let A := 64*(K+1)*L+8+2*M
  have h₁ : 64*tiltEnergy (Uniform.Cubic.frequency Y θ 1) ≤ A*x := by
    unfold A x
    linarith only [fe,db,mul_nonneg reg.mn (zero_le_one.trans db)]
  have h₂ : 4*x + coreBound n p M ≤ A*x := by
    have u := mul_le_mul_of_nonneg_left hd reg.mn
    have z := mul_nonneg (mul_nonneg (show 0 ≤ K+1 by positivity) ln) (zero_le_one.trans db)
    unfold A x coreBound
    linarith only [hd,u,z]
  refine (add_le_add (exp_le_exp.mpr h₁)
    ((mul_le_mul_of_nonneg_right (two_p_sq hd) (exp_pos _).le).trans ?_)).trans
    (show exp (A*x)+exp (A*x) ≤ _ from ?_)
  · rw [←exp_add]
    exact exp_le_exp.mpr h₂
  · rw [←two_mul]
    have a : 2 ≤ exp x := by linarith [show 1 ≤ x from db,add_one_le_exp x]
    exact (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans_eq
      (by rw [←exp_add];unfold x A;congr 1;ring)

theorem partial_int (hv : ν = W₁ ∨ ν = W₂) (Y : Rows n p) (θ d : Vec p) (y : ℝ)
    (z : ι → ℂ) (j : ∀ i,Fin (q i) → Fin p × Fin p) (N : ℕ) :
    Integrable (fun w => mg Y θ d y w * expPartial N (polynomial Y z j w)) (sample ν n) := by
  simp_rw [expPartial,mul_sum,←mul_div_assoc]
  exact integrable_finset_sum _ (fun l _ => (power_word_int hv Y θ d y z j l).div_const _)

theorem chart_int (hv : ν = W₁ ∨ ν = W₂) (Y : Rows n p) (θ d : Vec p) (y : ℝ)
    (z : ι → ℂ) (j : ∀ i,Fin (q i) → Fin p × Fin p) (qs : ∀ i,q i ≤ 3) :
    Integrable ((chart Y (pad j) 51).indicator
      (fun w => mg Y θ d y w*Complex.exp (polynomial Y z j w))) (sample ν n) := by
  let C := exp ((∑ i,‖z i‖)*51^3)
  refine Integrable.mono' (((score_bd (freq Y θ 1)).ex.int (sample ν n)).mul_const C)
    ((Measurable.indicator ?_ (chart_meas ..)).aestronglyMeasurable) ?_
  · unfold mg Uniform.Cubic.pair polynomial noiseSlot gram fitLinear weighted
    fun_prop
  · filter_upwards [support_sample (n:=n) (law_bound hv)] with w hw
    by_cases h : w ∈ chart Y (pad j) 51
    · rw [Set.indicator_of_mem h,norm_mul,charge_le Y θ hw]
      exact mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm _).trans
        (exp_le_exp.mpr (poly_bound qs (by norm_num) le_rfl ((pad_iff qs).mp h)))) (exp_pos _).le
    · rw [Set.indicator_of_not_mem h,norm_zero]
      exact mul_nonneg (exp_pos _).le (exp_pos _).le

end HD44.Six.MarkLF
