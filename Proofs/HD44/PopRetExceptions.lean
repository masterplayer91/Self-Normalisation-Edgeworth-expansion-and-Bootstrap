import HD44.PopRetChart
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Counts.SparseRank (order)
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}


def broken (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (E : Set (Vec p)) (B : ℝ) (m : ℕ) :=
  {X : Rows m p | ¬ ∀ j i, |frozenBase n F V E X j i| ≤ B}

theorem broken_meas (n : ℕ) [NeZero n] (F : Fin p → Cubic p)
    (V : ∀ j, Fin (F j).count → ℝ) (me : MeasurableSet E) (B : ℝ) (m : ℕ) :
    MeasurableSet (broken n F V E B m) := by
  have h (j : Fin p) (r : Fin (F j).count) :
      Measurable (fun X : Rows m p => frozenBase n F V E X j r) := by
    have eq (X : Rows m p) : (kept E X)ᶜ = univ.filter (fun i => X i ∉ E) := by
      ext i; simp [kept]
    simp only [frozenBase,eq,sum_filter]
    exact measurable_const.add (Finset.measurable_sum _ (fun i _ =>
      Measurable.ite (show MeasurableSet {X : Rows m p | X i ∉ E} from
        ((measurable_pi_apply i) me).compl)
        (((F j).row_m n r).comp (measurable_pi_apply i)) measurable_const))
  have eq : broken n F V E B m =
      (⋂ j,⋂ i,{X : Rows m p | |frozenBase n F V E X j i| ≤ B})ᶜ := by
    ext X;simp [broken]
  rw [eq]
  exact (MeasurableSet.iInter (fun j => MeasurableSet.iInter
    (fun i => measurableSet_le (h j i).abs measurable_const))).compl

theorem short_meas (me : MeasurableSet E) (m : ℕ) :
    MeasurableSet {X : Rows m p | 2*(kept E X).card < m} := by
  have h : Measurable (fun X : Rows m p => (kept E X).card) := by
    have w (X : Rows m p) : (kept E X).card = ∑ i : Fin m, if X i ∈ E then 1 else 0 := by
      simp [kept,←sum_filter]
    simp_rw [w]
    exact Finset.measurable_sum _ (fun i _ => Measurable.ite
      ((measurable_pi_apply i) me) measurable_const measurable_const)
  exact measurableSet_lt (measurable_const.mul h) measurable_const

theorem block_transfer {D : Set (Rows m p)} (md : MeasurableSet D)
    (bn : 0 ≤ B) (jp : 0 < J) (ln : 0 ≤ L)
    (norm : ∀ j,(F j).Normalized n P A)
    (hd : On r₀ I) (tr : ∑ j,r₀ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (ine : I.Nonempty) (mp : 0 < m)
    (au : moveCost n p I.card m ≤ 1)
    (ch : ∀ X ∈ D,∀ j i,|after n F V X j i| ≤ B)
    (Q W : RowLaw p) (eq : E = retained n F I J)
    (nz : (Q:Measure (Vec p)) E ≠ 0) (pr : (Q:Measure (Vec p)).real Eᶜ ≤ 1/8)
    (cond : (W:Measure (Vec p)) = ProbabilityTheory.cond (Q:Measure (Vec p)) E)
    (reg : ∀ h : ℕ, m ≤ 2*h → h ≤ m →
      ∀ U : ∀ j, Fin (F j).count → ℝ, (∀ j i,|U j i| ≤ B) →
        ‖∫ X,blockWave n F U s r₀ z t X ∂sample W h‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p))) :
    ‖∫ X in D,blockWave n F V s r₀ z t X ∂sample Q m‖ ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) +
      envelope A B J L I.card * (exp (-(m:ℝ)/8)+(sample Q m).real (broken n F V E B m)) +
      envelope A B J L I.card * (sample Q m).real Dᶜ := by
  have me : MeasurableSet E := eq.symm ▸ retained_meas ..
  have kn := (exp_pos ((L+1)*I.card*(3*major A B J))).le
  let B₁ := {X : Rows m p | 2*(kept E X).card < m}
  let B₂ := broken n F V E B m
  have mb : MeasurableSet (B₁ ∪ B₂) := (short_meas me m).union (broken_meas n F V me B m)
  have c := (measureReal_union_le (μ:=sample Q m) B₁ B₂).trans
    (add_le_add (count_bad me pr m) le_rfl)
  have u := refill_mp me nz W cond m
  refine (chart_average (a:=refill E) u md mb (block_meas ..) kn (exp_pos _).le
    (fun X hx => chart_bound bn jp ln norm hd tr (ch X hx) s z t) ?_).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left c kn)) le_rfl)
  intro X hx
  have b : ∀ j i,|frozenBase n F V E X j i| ≤ B :=
    not_not.mp (fun w => hx (Or.inr w))
  let S := kept E X
  have low : m ≤ 2*S.card := le_of_not_gt (fun w => hx (Or.inl w))
  have high : S.card ≤ m := (card_le_univ S).trans (Fintype.card_fin m).le
  haveI : NeZero S.card := ⟨by omega⟩
  have us : moveCost n p I.card S.card ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr high) (scale_pos ine).le).trans au
  constructor
  · have q : ∀ᵐ x ∂(W:Measure (Vec p)),x ∈ retained n F I J := by
      rw [cond,←eq]
      exact ae_cond_mem me
    have y : ∀ᵐ Y ∂sample W S.card,∀ i,Y i ∈ retained n F I J :=
      ae_all_iff.mpr fun i => (sample_row_preserving W i).quasiMeasurePreserving.ae q
    filter_upwards [(project_mp S W).quasiMeasurePreserving.ae y] with Y hy
    rw [refill_wave,norm_mul,wave_norm,one_mul]
    exact active_bound bn jp ln norm b hd tr ine hy us s z t
  · rw [refill_norm]
    exact reg _ low high _ b

end Osc.Retain
end HD44.Six
