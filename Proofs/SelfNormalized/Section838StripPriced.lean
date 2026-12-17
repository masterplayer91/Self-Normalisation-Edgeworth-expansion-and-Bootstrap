import SelfNormalized.Section838StripActive
import SelfNormalized.Section838StripDiscount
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
set_option maxHeartbeats 1350000
open Set
variable [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]
variable (w : Weights ι p)

/-- The residual exceptional event is a union of *deterministic* one-column
tests on the original data. There is no bootstrap refitting in this event. -/
def low_projection (n p : ℕ) (r z t s : ℝ) :=
  {x : Rows n p | ∃ j, s-margin p s ≤ component x j ∧ proj n r z j x < t}

/-- An explicit upper bound for the Section837Coverage strip. The argument
combines the crossing prices under each tilted product measure, a single
exception for thin crossings and the unconditional large-width cost.
All scalar profiles use deterministic centers and deterministic radii. -/
theorem priced_band {Λ f charge z t : ℝ} (zn' : 0 ≤ z)
    (hz : |z| ≤ L₀*√(logSize (k+m) p)) (ep : 0 < δ)
    (ef : c = 7*charge/f) (law : dataClass P M κ U) (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L)
    (bal₁ : k+m ≤ 3*k) (bal₂ : k+m ≤ 3*m)
    (hn : 0 ≤ H) (cn : 0 ≤ c) (nn : ∀ j,0 ≤ ω j) (ws : ∑ j,ω j ≤ C)
    (rp : 0 < r) (gn : 0 ≤ g) (gb : g ≤ B*√D) (sl : 1+|s| ≤ L*√D)
    (lw : weight A ρ u ≤ L) (cb : densityScale p*c ≤ b)
    (dd : logSize (k+m) p ≤ D) (up : D ≤ Λ*logSize (k+m) p)
    (ss : |s| ≤ L₀*√(logSize (k+m) p)) (dsmall : d^2 ≤ D/(k+m:ℕ))
    (rs : logSize (k+m) p^3/(k+m:ℕ) ≤ 1) :
    let n := k+m
    let Y := rowScore P w τ d
    let W := fun x : Rows n p => half w n D M τ B L d Y H c ω (halves k m x).1 +
                     half w n D M τ B L d Y H c ω (halves k m x).2

    let Z := fun x : Rows n p => maximum .upper x + g*empirical Y x
    let u := fun x : Rows n p => 7*(charge*bill (logSize n p ^3/n) H
        (logSize n p ^3/(n:ℝ)^2) ω x)/f
    let V := fun x : Rows n p =>
      w.radius n D M τ B L d Y (halves k m x).1 +
      w.radius n D M τ B L d Y (halves k m x).2 + u x
    let μ := Base.sample P n
    let E := {x | |maximum .upper x + shift n (scaled n g Y) x - s| ≤ W x ∧ densityScale p*W x < 1}
    let T := rateConstant M τ (L₀*r) B (L₀^2) L C H Λ b * (logSize n p ^3/n)

    let β := budget n p M τ (L₀*r) B (L₀^2) L D C H c
    let scatter := markCost (M+1) (L₀*r) (L₀^2)*(logSize n p/n)
    let R := fun j l => profile (tilt n l P z r j)
        (adjusted n (s/(2*√n)) j (scaled n g Y)) δ
    μ.real (closeBand Z V s) ≤
      (μ.real (low_projection n p r z t s) +
        discountCost n p M r z t * ∑ j : Fin p,
          (R j m + R j k)*(5*β+2*(|s|+1/densityScale p+1)*scatter+δ)) + T := by
  intro n Y W Z u' V μ E T β scatter R'
  have raw : μ.real (closeBand Z V s) ≤ μ.real E + T :=
    narrow (τ:=τ) (d:=d) (s:=s) (g:=g) (ω:=ω) (ρ:=ρ) (u:=u) w
      ef law mn bn ln bal₁ bal₂ hn cn nn ws rp.le gn gb sl lw cb dd up ss dsmall rs
  apply raw.trans
  refine add_le_add ?_ le_rfl
  have qp : 0 < densityScale p := by unfold densityScale; positivity
  let H₁ := scaled n g Y
  let A₁ := fun j : Fin p =>
    {x : Rows n p | |component x j + shift n H₁ x - s| ≤ W x ∧ W x ≤ 1/densityScale p}
  let G := fun j : Fin p => A₁ j ∩ {x | t ≤ proj n r z j x}
  have ym := (actual_score law mn w τ d).meas
  have wm := half_meas (m:=k) (n:=n) (D:=D) (M:=M) (τ:=τ) (B:=B)
    (L:=L) (d:=d) (H:=H) (c:=c) (ω:=ω) w ym
  have zm := half_meas (m:=m) (n:=n) (D:=D) (M:=M) (τ:=τ) (B:=B)
    (L:=L) (d:=d) (H:=H) (c:=c) (ω:=ω) w ym
  have le₁ : k ≤ k+m := by omega
  have le₂ : m ≤ k+m := by omega
  have wn := (half_guard w le₁ mn bn ln gn gb sl dd lw hn cn nn Y τ d).2
  have zn := (half_guard w le₂ mn bn ln gn gb sl dd lw hn cn nn Y τ d).2

  have sub : E ⊆ low_projection n p r z t s ∪ ⋃ j, G j := by
    intro x hx
    obtain ⟨j,lo,close,th⟩ := active wn zn x hx.1 hx.2
    rcases lt_or_ge (proj n r z j x) t with bad | good
    · exact Or.inl ⟨j,lo,bad⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j,⟨close,th⟩,good⟩)
  have wmeas : Measurable W := by
    unfold W
    have h : Measurable (halves (α:=Vec p) k m) := by unfold halves; fun_prop
    exact (wm.comp h.fst).add (zm.comp h.snd)
  have em (j : Fin p) : MeasurableSet (A₁ j) := by
    have fm : Measurable H₁ := measurable_const.mul ym
    have cm : Measurable (fun x : Rows n p => component x j + shift n H₁ x) := by
      unfold component columnNorm shift; fun_prop
    exact (measurableSet_le (cm.sub_const s).abs wmeas).inter (measurableSet_le wmeas measurable_const)
  have one (j : Fin p) : μ.real (G j) ≤
      discountCost n p M r z t * ((R' j m + R' j k)*(5*β+2*(|s|+1/densityScale p+1)*scatter+δ)) := by
    apply (discount (t:=t) law rp zn' j (A₁ j) (em j)).trans
    refine mul_le_mul_of_nonneg_left ?_ (by exact exp_nonneg _)
    exact one_column (τ:=τ) (d:=d) (s:=s) (g:=g) (ω:=ω) (ρ:=ρ) (u:=u) w hz ep
      (by positivity : 0 ≤ 1/densityScale p) law mn bn ln bal₁ bal₂ hn cn nn ws rp.le
      gn gb sl lw dd dsmall rs j j
  apply (measureReal_mono sub).trans
  apply (measureReal_union_le _ _).trans
  rw [Finset.mul_sum]
  exact add_le_add le_rfl ((measureReal_iUnion_fintype_le G).trans (sum_le_sum fun j _ => one j))

#print axioms priced_band
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
