import SelfNormalized.Section838StripMotion
import SelfNormalized.Section838StripRate
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 1200000
open Set
section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ)

/-- Scalar interval concentration at resolution ε. Widths in this definition
are deterministic, on one block, without a fitted critical value. -/
def profile (ε : ℝ) := sSup (Set.range fun z : ℝ × ℝ =>
  μ.real {x | |f x-z.1| ≤ |z.2|} / (|z.2|+ε))

theorem profile_finite (ep : 0 < δ) :
    0 ≤ profile μ f δ ∧ profile μ f δ ≤ 1/δ ∧
    ∀ z d : ℝ,0 ≤ d →
      μ {x | |f x-z| ≤ d} ≤ ENNReal.ofReal (profile μ f δ*d+profile μ f δ*δ) := by
  let F := fun z : ℝ × ℝ => μ.real {x | |f x-z.1| ≤ |z.2|} / (|z.2|+δ)
  have h : ∀ z,F z ≤ 1/δ := fun z =>
    (div_le_div_of_nonneg_right measureReal_le_one (by positivity : 0≤|z.2|+δ)).trans
      (div_le_div_of_nonneg_left zero_le_one ep (le_add_of_nonneg_left (abs_nonneg _)))
  have cost (z : ℝ × ℝ) : F z ≤ profile μ f δ :=
    le_csSup (show BddAbove (Set.range F) from
      ⟨1/δ,by rintro _ ⟨z,rfl⟩;exact h z⟩) (Set.mem_range_self z)
  refine ⟨(show 0 ≤ F (0,0) from div_nonneg measureReal_nonneg (by positivity)).trans (cost _),
    csSup_le (Set.range_nonempty F) (by rintro _ ⟨z,rfl⟩;exact h z),?_⟩
  intro z d dn
  have q := cost (z,d)
  dsimp only [F] at q
  rw [abs_of_nonneg dn,div_le_iff₀ (by positivity),mul_add] at q
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal q)

theorem profile_strip (ν:Measure β) [IsProbabilityMeasure ν] (Y:β→ℝ) (w:α→ℝ)
    (s:ℝ) (ep:0<δ) (fm:Measurable f) (ym:Measurable Y) (wm:Measurable w)
    (wi:Integrable w μ) (wn:∀ x,0 ≤ w x) (wb:(∫x,w x ∂μ) ≤ b) :
    (μ.prod ν).real {z| |f z.1+Y z.2-s|≤w z.1} ≤ profile ν Y δ * (b+δ) := by
  obtain ⟨cn,_,conc⟩ := profile_finite ν Y ep
  have e := half_strip μ ν f Y w s _ _ fm ym wm wi wn cn (mul_nonneg cn ep.le) conc
  have u := ENNReal.toReal_mono ENNReal.ofReal_ne_top e
  rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg cn (integral_nonneg wn))
    (mul_nonneg cn ep.le)),←mul_add] at u
  exact u.trans (mul_le_mul_of_nonneg_left (add_le_add wb le_rfl) cn)
end

/-- A thin crossing on one column, treated on a single product law. The only
remaining probabilities are ordinary scalar intervals on independent blocks. -/
theorem crossing [NeZero (k+m)] (P : ProbabilityMeasure (Vec p)) (s : ℝ)
    (j : Fin p) (fm : Measurable Y) (ep : 0 < δ) (dn : 0 ≤ d)
    (w₁ : Rows k p → ℝ) (w₂ : Rows m p → ℝ) (wm₁ : Measurable w₁) (wm₂ : Measurable w₂)
    (v₁ : ∀ x,(shift (k+m) Y x)^2 ≤ w₁ x) (v₂ : ∀ x,(shift (k+m) Y x)^2 ≤ w₂ x)
    (w₁i : Integrable w₁ (Base.sample P k)) (w₂i : Integrable w₂ (Base.sample P m))
    (w₁b : (∫x,w₁ x ∂Base.sample P k) ≤ b) (w₂b : (∫x,w₂ x ∂Base.sample P m) ≤ b)
    (q₁i : Integrable (fun x => (squareHalf (k+m) j x)^2) (Base.sample P k))
    (q₂i : Integrable (fun x => (squareHalf (k+m) j x)^2) (Base.sample P m))
    (q₁b : (∫x,(squareHalf (k+m) j x)^2 ∂Base.sample P k) ≤ C)
    (q₂b : (∫x,(squareHalf (k+m) j x)^2 ∂Base.sample P m) ≤ C) :
    let n := k+m
    let W := fun x:Rows n p => w₁ (halves k m x).1+w₂ (halves k m x).2
    let c := s/(2*√n)
    let R := fun l => profile (Base.sample P l) (adjusted n c j Y) δ
    (Base.sample P n).real {x| |component x j + shift n Y x - s| ≤ W x ∧ W x ≤ d} ≤
      (R m+R k)*(5*b+2*(|s|+d+1)*C+δ) := by
  intro n W c R
  let u {i : ℕ} (w : Rows i p → ℝ) (x : Rows i p) :=
    5*w x+2*(|s|+d+1)*(squareHalf n j x)^2
  let E {i l:ℕ} (w:Rows i p→ℝ):Set (Rows i p×Rows l p):=
      {z| |adjusted n c j Y z.1+adjusted n c j Y z.2-s|≤u w z.1}
  have um {i : ℕ} {w : Rows i p → ℝ} (wm : Measurable w) :
      Measurable (u w) := by unfold u squareHalf;fun_prop
  have em {i l : ℕ} {w : Rows i p → ℝ} (wm : Measurable w) :
      MeasurableSet (E (l:=l) w) :=
    measurableSet_le ((((adjusted_meas n c j fm).comp measurable_fst).add
      ((adjusted_meas n c j fm).comp measurable_snd)).sub_const s).abs
      ((um wm).comp measurable_fst)
  have one {i l:ℕ} (w:Rows i p→ℝ) (wm:Measurable w)
      (v : ∀ x,(shift n Y x)^2 ≤ w x)
      (wi : Integrable w (Base.sample P i)) (wb : (∫x,w x ∂Base.sample P i) ≤ b)
      (qi : Integrable (fun x => (squareHalf n j x)^2) (Base.sample P i))
      (qb : (∫x,(squareHalf n j x)^2 ∂Base.sample P i) ≤ C) :
      ((Base.sample P i).prod (Base.sample P l)).real (E (l:=l) w) ≤
        R l*(5*b+2*(|s|+d+1)*C+δ) := by
    have ui : Integrable (u w) (Base.sample P i) := (wi.const_mul _).add (qi.const_mul _)
    have un (x) : 0 ≤ u w x := add_nonneg
      (mul_nonneg (by norm_num) ((sq_nonneg _).trans (v x)))
      (mul_nonneg (by positivity) (sq_nonneg _))
    refine profile_strip (Base.sample P i) (adjusted n c j Y) (Base.sample P l)
      (adjusted n c j Y) (u w) s ep (adjusted_meas n c j fm) (adjusted_meas n c j fm)
      (um wm) ui un ?_
    unfold u
    rw [integral_add (wi.const_mul 5) (qi.const_mul _),integral_const_mul,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left wb (by norm_num))
      (mul_le_mul_of_nonneg_left qb (by positivity))
  let A := (E (l:=m) w₁) ∪ Prod.swap ⁻¹' E (l:=k) w₂
  have am : MeasurableSet A := (em wm₁).union ((em wm₂).preimage measurable_swap)
  have sub : {x:Rows n p| |component x j + shift n Y x - s| ≤ W x ∧ W x ≤ d} ⊆
      halves k m ⁻¹' A := by
    rintro x ⟨hx,bd⟩
    have hc := moved_column (s:=s) (n:=n) rfl (halves k m x).1 (halves k m x).2 j
      (v₁ _) (v₂ _) bd
    rw [recover_halves] at hc
    rcases hc hx with h|h
    · exact Or.inl h
    · apply Or.inr
      change |adjusted n c j Y (halves k m x).2+adjusted n c j Y (halves k m x).1-s| ≤ _
      rw [add_comm]
      exact h
  apply (measureReal_mono sub).trans
  rw [(iid_halves_preserving P k m).measureReal_preimage am.nullMeasurableSet]
  apply (measureReal_union_le _ _).trans
  rw [Measure.measurePreserving_swap.measureReal_preimage (em (l:=k) wm₂).nullMeasurableSet,add_mul (R m)]
  exact add_le_add (one w₁ wm₁ v₁ w₁i w₁b q₁i q₁b) (one w₂ wm₂ v₂ w₂i w₂b q₂i q₂b)

#print axioms crossing
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
