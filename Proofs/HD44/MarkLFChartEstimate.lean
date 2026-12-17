import HD44.MarkLFChartReplace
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

/-- Uniform absolute error for replacing the chart-restricted exponential by its
full-space finite Taylor polynomial. The polynomial mass may be proportional to kD. -/
theorem uniform_replace (mn : 0 ≤ M) (kn : 0 ≤ K) (ln : 0 ≤ L) (gn : 0 ≤ G)
    (hp : 3 ≤ H) (κ : ℝ) :
    ∃ δ τ : ℝ, 0 < δ ∧ 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
    ∀ (ι : Type) [Fintype ι] (q : ι → ℕ), (∀ i,q i ≤ 3) →
    ∀ (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p) (y : ℝ),
      ∑ i,‖z i‖ ≤ δ*((I.card:ℝ)*Dsize n p) →
    ‖chartTransform Y θ d y ν z j -
      ∫ w,mg Y θ d y w*expPartial (cutoff H I n) (polynomial Y z j w) ∂sample ν n‖ ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) := by
  let R := chartExponent G K L M
  have rp : 0 ≤ R := by unfold R chartExponent;positivity
  obtain ⟨τ,tt,a⟩ := chart_limits hp rp
  let δ := exp (-(R+2))/51^3
  refine ⟨δ,min τ (Mill.limit 1 M K),by unfold δ;positivity,
    lt_min tt (Mill.limit_pos _ _ _ mn),?_⟩
  intro n p hn hp' rate P Y std law des ν hv I ne io θ d ht tp ι i1 q qs z j y mass
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp rate
  obtain ⟨kd,nl,room,nm⟩ := a n p r₁ I ne io
  have reg := reg_of_limit mn zero_lt_one std r₂ des
  refine replace_chart reg hv law ne ht kn ln tp kd qs mass gn d y rfl (R:=R) rfl nl ?_ ?_ nm
  · unfold δ;exact le_of_eq (by ring)
  · refine le_trans ?_ room
    apply mul_le_mul_of_nonneg_right _ mu_pos.le
    have b := exp_le_one_iff.mpr (by linarith : -(R+2) ≤ 0)
    have pos := mul_nonneg (Nat.cast_nonneg (α:=ℝ) I.card) (zero_le_one.trans (size_lb (n:=n) (p:=p)))
    unfold δ
    linarith only [mul_le_mul_of_nonneg_right b pos]

/-- Fitted low-frequency expansion down to total noise degree three, on the original
chart with no exponential truncation. -/
theorem chart_estimate (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (gn : 0 ≤ G) (c₀ B : ℝ) :
    ∃ C g : ℝ, 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      On d I → ∑ j,d j^2 = 1 →
    ∀ y : ℝ, |y| ≤ c₀*√(I.card:ℝ)*(√(Dsize n p))^3 →
    ∀ (ι : Type) [Fintype ι] (q : ι → ℕ), (∀ i,1 ≤ q i) → (∀ i,q i ≤ 3) →
    ∀ (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p),
    ∀ ρ : Fin p → ℝ, (∀ r,0 ≤ ρ r) →
      ∑ i,‖z i‖ ≤ B*I.card →
      (∀ r, ∑ i,‖z i‖ * multiplicity (j i) r ≤ B*I.card*ρ r) →
    ‖chartTransform Y θ d y ν z j - lowerTaylor Y θ d y ν z j‖ ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) +
      exp (quadratic Y θ/2 - g*y^2 + C*I.card) * budget Y I ρ M := by
  obtain ⟨C,g,gp,τ,tt,a⟩ := ceiling_estimate mn kp kn ln (le_refl (3:ℝ)) c₀ B
  obtain ⟨δ,σ,dp,sp,b⟩ := uniform_replace mn kn ln gn (le_refl (3:ℝ)) κ
  refine ⟨C,g,gp,min τ (min σ (exp (-(B/δ))^4)),lt_min tt (lt_min sp (by positivity)),?_⟩
  intro n p hn hp' rate P Y std law des ν hv I ne io θ d ht tp hd unit y lo ι i1 q qp qs z j
    ρ rp mass inc
  obtain ⟨r₁,r'⟩ := lt_min_iff.mp rate
  obtain ⟨r₂,r₃⟩ := lt_min_iff.mp r'
  have lg := cutoff_log r₃
  have dx : B/δ ≤ Dsize n p := by linarith [log_dim_room (n:=n) (p:=p),size_lb (n:=n) (p:=p)]
  have msg := mass.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ dp).mp dx)
    (Nat.cast_nonneg (α:=ℝ) I.card))
  have x := b n p r₂ P Y std law des ν hv I ne io θ d ht tp ι q qs z j y
    (msg.trans_eq (by ring))
  have yy := a n p r₁ P Y std law des ν hv I ne io θ d ht tp hd unit y lo ι q qp qs z j ρ
    rp mass inc
  refine le_trans ?_ (add_le_add x yy)
  simpa only [dist_eq_norm] using dist_triangle (chartTransform Y θ d y ν z j)
    (∫ w,mg Y θ d y w*expPartial (cutoff 3 I n) (polynomial Y z j w) ∂sample ν n)
    (lowerTaylor Y θ d y ν z j)

end HD44.Six.MarkLF
