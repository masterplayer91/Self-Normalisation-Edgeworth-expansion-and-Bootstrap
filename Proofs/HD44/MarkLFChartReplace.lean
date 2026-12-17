import HD44.MarkLFChartIntegrals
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

def chartTransform (Y : Rows n p) (θ d : Vec p) (y : ℝ) (ν : ProbabilityMeasure ℝ)
    (z : ι → ℂ) (j : ∀ i,Fin (q i) → Fin p × Fin p) : ℂ :=
  ∫ w in chart Y (pad j) 51, mg Y θ d y w*Complex.exp (polynomial Y z j w) ∂sample ν n

def chartExponent (G K L M : ℝ) := G+(64*(K+1)*L+9+2*M)

theorem replace_chart (reg : Regular P M Y) (hv : ν = W₁ ∨ ν = W₂)
    (law : spectralBounds P κ K) (ne : I.Nonempty) (ht : On θ I)
    (kn : 0 ≤ K) (ln : 0 ≤ L)
    (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (kd : (I.card:ℝ) ≤ Dsize n p)
    {z : ι → ℂ} {j : ∀ i,Fin (q i) → Fin p × Fin p}
    (qs : ∀ i,q i ≤ 3) (mass : ∑ i,‖z i‖ ≤ A)
    (gn : 0 ≤ G) (d : Vec p) (y : ℝ)
    (eqD : D = (I.card:ℝ)*Dsize n p) (eqR : R = chartExponent G K L M)
    (nl : D ≤ N) (small : A*51^3 ≤ exp (-(R+2))*D)
    (room : 4*(R*D+A*51^3)*mu n p ≤ 1) (nm : 12*(N:ℝ)*mu n p ≤ 1) :
    ‖chartTransform Y θ d y ν z j -
      ∫ w,mg Y θ d y w*expPartial N (polynomial Y z j w) ∂sample ν n‖ ≤ exp (-G*D) := by
  have rp : 0 ≤ R := by rw [eqR,chartExponent];have := reg.mn;positivity
  have dl : 1 ≤ D := by
    rw [eqD]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast ne.card_pos) size_lb
  rw [chartTransform,←integral_indicator (chart_meas ..),
    ←integral_sub (chart_int hv _ _ _ _ _ _ qs) (partial_int hv ..)]
  refine (norm_integral_le_of_norm_le
    ((charge_int (ν:=ν) Y θ).const_mul (exp (-R*D))) ?_).trans ?_
  · filter_upwards [support_sample (n:=n) (law_bound hv)] with w hw
    exact chart_cost reg hw qs mass rp nl dl small room nm θ d y
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left
      (charge_avg reg hv law ne ht kn ln tp kd) (exp_pos _).le).trans_eq ?_
    rw [←exp_add,eqD,eqR,chartExponent]
    congr 1;ring

theorem chart_limits (hp : 3 ≤ H) (rp : 0 ≤ R) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      let D := (I.card:ℝ)*Dsize n p
      let N := cutoff H I n
      (I.card:ℝ) ≤ Dsize n p ∧ D ≤ N ∧
      4*(R*D+D)*mu n p ≤ 1 ∧ 12*(N:ℝ)*mu n p ≤ 1 := by
  let F := 4*(R+1)+12*(H+2)
  have hn : 0 ≤ H := by linarith
  have fp : 0 ≤ F := by unfold F;positivity
  refine ⟨exp (-(max 2 (192*F)))^4,by positivity,?_⟩
  intro n p hn' hp' rate I ne io
  have z := (cutoff_log rate).le
  have z2 := (le_max_left ..).trans z
  have ub := (le_max_right ..).trans z
  obtain ⟨_,_,kd,_⟩ := small_order z2 io
  have kc := order_cost z2 fp ub io
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  let D := (I.card:ℝ)*Dsize n p
  have dl : 1 ≤ D := one_le_mul_of_one_le_of_one_le ku size_lb
  have nl : D ≤ (cutoff H I n:ℝ) := by
    have b := le_mul_of_one_le_left (zero_le_one.trans dl) (show 1 ≤ H by linarith)
    unfold cutoff
    push_cast
    exact (b.trans (Nat.le_ceil _)).trans (le_add_of_nonneg_right zero_le_one)
  have aux : F*D*mu n p ≤ 1 := by
    refine le_trans ?_ kc
    rw [show eps n p = mu n p*Dsize n p by rw [eps,←mu_sq];ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_self_pow₀ ku (by decide : (3:ℕ) ≠ 0)) fp)
      (mul_nonneg mu_pos.le (zero_le_one.trans size_lb)))
    exact le_of_eq (by unfold D;ring)
  refine ⟨kd,nl,?_,?_⟩
  · refine le_trans ?_ aux
    apply mul_le_mul_of_nonneg_right _ mu_pos.le
    change 4*(R*D+D) ≤ F*D
    unfold F
    linarith only [mul_nonneg (show 0 ≤ H+2 by positivity) (zero_le_one.trans dl)]
  · refine le_trans ?_ aux
    apply mul_le_mul_of_nonneg_right _ mu_pos.le
    have u := (cutoff_sizes (n:=n) hp ne).2
    change 3*(cutoff H I n:ℝ) ≤ 3*(H+2)*D at u
    unfold F
    linarith only [u,mul_nonneg (show 0 ≤ R+1 by positivity) (zero_le_one.trans dl)]

end HD44.Six.MarkLF
