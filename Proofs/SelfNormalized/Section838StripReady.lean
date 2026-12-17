import SelfNormalized.Section838StripRate
import SelfNormalized.Section838StripCoord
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
set_option maxHeartbeats 900000

variable [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]
variable (w : Weights ι p)

theorem halves_tail {w : Rows k p → ℝ} {z : Rows m p → ℝ} {q : ℝ}
    (P : ProbabilityMeasure (Vec p)) (qn : 0 ≤ q)
    (wm : Measurable w) (zm : Measurable z)
    (wn : ∀ x,0 ≤ w x) (zn : ∀ y,0 ≤ z y)
    (wi : Integrable w (Base.sample P k)) (zi : Integrable z (Base.sample P m))
    (wb : (∫x,w x ∂Base.sample P k) ≤ b) (zb : (∫y,z y ∂Base.sample P m) ≤ b) :
    (Base.sample P (k+m)).real {x | 1 ≤ q*(w (halves k m x).1 + z (halves k m x).2)} ≤
       q*(2*b) := by
  let E := {v : Rows k p × Rows m p | 1 ≤ q*(w v.1 + z v.2)}
  have em : MeasurableSet E := measurableSet_le measurable_const
    (measurable_const.mul ((wm.comp measurable_fst).add (zm.comp measurable_snd)))
  change (Base.sample P (k+m)).real ((halves k m) ⁻¹' E) ≤ _
  rw [(iid_halves_preserving P k m).measureReal_preimage em.nullMeasurableSet]
  exact thick qn wn zn wi zi wb zb

theorem tail_all {Λ : ℝ}
    (law : dataClass P M κ U) (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L)
    (bal₁ : k+m ≤ 3*k) (bal₂ : k+m ≤ 3*m)
    (hn : 0 ≤ H) (cn : 0 ≤ c) (nn : ∀ j,0 ≤ ω j) (ws : ∑ j,ω j ≤ C)
    (rn : 0 ≤ r) (gn : 0 ≤ g) (gb : g ≤ B*√D) (sl : 1+|s| ≤ L*√D)
    (lw : weight A ρ u ≤ L) (cb : densityScale p*c ≤ b)
    (dd : logSize (k+m) p ≤ D) (up : D ≤ Λ*logSize (k+m) p)
    (ss : |s| ≤ L₀*√(logSize (k+m) p)) (dsmall : d^2 ≤ D/(k+m:ℕ))
    (rs : logSize (k+m) p^3/(k+m:ℕ) ≤ 1) :
    let n := k+m
    let Y := rowScore P w τ d
    let W := fun x : Rows n p => half w n D M τ B L d Y H c ω (halves k m x).1 +
                     half w n D M τ B L d Y H c ω (halves k m x).2
    let E := {x | 1 ≤ densityScale p*W x}
    let T := rateConstant M τ (L₀*r) B (L₀^2) L C H Λ b * (logSize n p ^3/n)
    (Base.sample P n).real E ≤ T ∧ ∀ j,(tilt n n P s r j).real E ≤ T := by
  intro n Y W E T
  have qn : 0 ≤ densityScale p := by unfold densityScale; positivity
  have ym := (actual_score law mn w τ d).meas
  have wm := half_meas (m:=k) (n:=n) (D:=D) (M:=M) (τ:=τ) (B:=B)
    (L:=L) (d:=d) (H:=H) (c:=c) (ω:=ω) w ym
  have zm := half_meas (m:=m) (n:=n) (D:=D) (M:=M) (τ:=τ) (B:=B)
    (L:=L) (d:=d) (H:=H) (c:=c) (ω:=ω) w ym
  have le₁ : k ≤ k+m := by omega
  have le₂ : m ≤ k+m := by omega
  have wn := (half_guard w le₁ mn bn ln gn gb sl dd lw hn cn nn Y τ d).1
  have zn := (half_guard w le₂ mn bn ln gn gb sl dd lw hn cn nn Y τ d).1
  obtain ⟨⟨wi,we⟩,wt⟩ := prices (s:=s) (r:=r) (L₀:=L₀) (d:=d) (τ:=τ) (C:=C) (D:=D) (H:=H) (ω:=ω) w law mn bn ln le₁ bal₁ dd dsmall rs hn cn nn ws rn ss
  obtain ⟨⟨zi,ze⟩,zt⟩ := prices (s:=s) (r:=r) (L₀:=L₀) (d:=d) (τ:=τ) (C:=C) (D:=D) (H:=H) (ω:=ω) w law mn bn ln le₂ bal₂ dd dsmall rs hn cn nn ws rn ss
  have cap := band_cost (M:=M) (τ:=τ) (A:=L₀*r) (B:=B) (K:=L₀^2) (L:=L)
    (C:=C) (H:=H) dd up cn cb
  have cost := (le_add_of_nonneg_right (sq_nonneg (rate n p))).trans cap
  refine ⟨(halves_tail (k:=k) (m:=m) P qn wm zm wn zn wi zi we ze).trans cost, ?_⟩
  intro j
  obtain ⟨wi',we'⟩ := wt j
  obtain ⟨zi',ze'⟩ := zt j
  let f := fun x : Vec p => (s/√n)*cut (r*√n/√(logSize n p)) (x j)
  have fm : Measurable f := measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have v := (cut_cap ss dd rn j).2
  let Q := rowTilt P f fm v
  have eq (l : ℕ) : tilt n l P s r j = Base.sample Q l := Base.sample_tilt_eq P f fm v l
  rw [eq k] at wi' we'
  rw [eq m] at zi' ze'
  rw [eq n]
  exact (halves_tail (k:=k) (m:=m) Q qn wm zm wn zn wi' zi' we' ze').trans cost

#print axioms tail_all
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
