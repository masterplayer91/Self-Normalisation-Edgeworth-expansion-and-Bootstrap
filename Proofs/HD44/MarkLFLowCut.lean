import HD44.MarkLFMixedEstimate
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

theorem common_gap :
    ∃ c, 0 < c ∧ ∀ ν, ν = W₁ ∨ ν = W₂ → gap ν c := by
  obtain ⟨a,h⟩ := strong_gap (ν:=W₁) (Or.inl rfl)
  obtain ⟨b,g⟩ := strong_gap (ν:=W₂) (Or.inr rfl)
  have mono {ν} {x y : ℝ} (hx : 0 < x) (le : x ≤ y) (h : gap ν y) : gap ν x := by
    refine ⟨hx,le.trans h.2.1,?_⟩
    intro z t za ta
    refine (h.2.2 z t za ta).trans ?_
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right le (by positivity)))) (integral_nonneg fun _ => norm_nonneg _)
  have pos := lt_min h.1 g.1
  refine ⟨min a b,pos,?_⟩
  rintro ν (rfl|rfl)
  · exact mono pos (min_le_left ..) h
  · exact mono pos (min_le_right ..) g

theorem low_range (ne : I.Nonempty)
    (eu : eps n p ≤ 1)
    (sm : H^2*(I.card:ℝ)^3 * eps n p ≤ 1)
    (lo : |y| ≤ H*√(I.card:ℝ)*(√(Dsize n p))^3) :
    y^2 * (I.card:ℝ)^2 ≤ n := by
  have ep := eps_pos (n:=n) (p:=p)
  have dy := pow_le_pow_left₀ (abs_nonneg _) lo 2
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity),←pow_mul,
    show (3:ℕ)*2 = 2*3 by decide,pow_mul,Real.sq_sqrt (zero_le_one.trans size_lb),←scale_sq] at dy
  have a := mul_le_mul_of_nonneg_right sm ep.le
  rw [one_mul] at a
  linarith only [mul_le_mul_of_nonneg_right (a.trans eu) (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right dy (sq_nonneg (I.card:ℝ))]

theorem low_cut (H L : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      (I.card:ℝ) ≤ 2*logInv n p ∧ (I.card:ℝ) ≤ Dsize n p ∧
      (I.card:ℝ)^3 * eps n p ≤ 1 ∧
      (L+1)^2 * (I.card:ℝ)^2 * mu n p ≤ 1 ∧
      ∀ y : ℝ, |y| ≤ H*√(I.card:ℝ)*(√(Dsize n p))^3 →
          y^2 * (I.card:ℝ)^2 ≤ n := by
  let Z := max 2 (192 * max 1 (max (H^2) ((L+1)^2)))
  refine ⟨exp (-Z)^4,by positivity,?_⟩
  intro n p hn hp rate I ne io
  have z := (cutoff_log rate).le
  have z2 := (le_max_left ..).trans z
  have ub := (le_max_right ..).trans z
  obtain ⟨_,km,kd,eu⟩ := small_order z2 io
  have a : ∀ x : ℝ, 0 ≤ x → x ≤ max 1 (max (H^2) ((L+1)^2)) →
      x*(I.card:ℝ)^3 * eps n p ≤ 1 :=
    fun x xn xu => order_cost z2 xn ((mul_le_mul_of_nonneg_left xu (by norm_num : (0:ℝ) ≤ 192)).trans ub) io
  have b := a 1 zero_le_one (le_max_left ..)
  rw [one_mul] at b
  refine ⟨km,kd,b,?_,fun y lo => low_range ne eu
    (a _ (sq_nonneg H) ((le_max_left ..).trans (le_max_right ..))) lo⟩
  have me : mu n p ≤ eps n p := by
    rw [show eps n p = mu n p*Dsize n p by rw [eps,←mu_sq];ring]
    exact le_mul_of_one_le_right mu_pos.le size_lb
  have ku : (1:ℝ) ≤ I.card := by exact_mod_cast ne.card_pos
  refine le_trans ?_ (a _ (sq_nonneg (L+1)) ((le_max_right ..).trans (le_max_right ..)))
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ku (by decide)) (sq_nonneg _))
    me mu_pos.le (by positivity)

end HD44.Six.MarkLF
