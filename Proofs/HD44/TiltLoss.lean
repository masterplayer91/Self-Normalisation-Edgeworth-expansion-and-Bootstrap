import HD44.Deficit
import HD44.Ac
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

open Wild45 (phi phase Weight W₁ W₂)
variable {Ω : Type*} [MeasurableSpace Ω]

theorem tilt_loss (Q : ProbabilityMeasure Ω) {g f : Ω → ℝ}
    (gm : Measurable g) (cap : ∀ x, |g x| ≤ L) (fm : Measurable f) :
    1 - ‖phi (Q:Measure Ω) f‖^2 ≤ exp (2*L)^2 *
      (1 - ‖phi (rowTilt Q g gm cap : Measure Ω) f‖^2) := by
  let ν := rowTilt Q g gm cap
  have inv {h : Ω → ℝ} (hi : Integrable h (ν:Measure Ω)) (hn : ∀ z, 0 ≤ h z) :
      (∫ z, h z ∂(Q:Measure Ω)) ≤ exp (2*L) * ∫ z, h z ∂(ν:Measure Ω) := by
    have eg : Integrable (fun z => exp (g z)) (Q:Measure Ω) :=
      int_bdd _ gm.exp (V:=exp L) (fun z => by rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr (le_trans (le_abs_self _) (cap z)))
    have ng : Measurable (-g) := gm.neg
    have b : ∀ z, |(-g) z| ≤ L := by simpa using cap
    have e : (rowTilt ν (-g) ng b : Measure Ω) = (Q:Measure Ω) :=
      tilted_neg_same eg
    have z := tilted_expectation_bound ν ng b hi hn
    rwa [e] at z
  let F := fun z : Ω × Ω => 1-cos (f z.1 - f z.2)
  have m : Measurable F := by unfold F; fun_prop
  have nn : ∀ z, 0 ≤ F z := fun z => sub_nonneg.mpr (cos_le_one _)
  have b : ∀ z, |F z| ≤ 2 := fun z => by
    rw [abs_of_nonneg (nn z)]; unfold F; linarith [neg_one_le_cos (f z.1 - f z.2)]
  have fi (μ : ProbabilityMeasure Ω) := int_bdd ((μ:Measure Ω).prod (μ:Measure Ω)) m b
  rw [deficit_identity _ _ fm,deficit_identity _ _ fm,integral_prod _ (fi Q),
      integral_prod _ (fi ν),sq,mul_assoc]
  have i := (int_bdd ((Q:Measure Ω).prod (ν:Measure Ω)) m b).integral_prod_left
  refine (integral_mono (fi Q).integral_prod_left (i.const_mul (exp (2*L))) ?_).trans ?_
  · intro x
    exact inv (int_bdd _ (m.comp (measurable_const.prodMk measurable_id))
      (fun z => b (x,z))) (fun z => nn (x,z))
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
  exact inv (fi ν).integral_prod_left (fun x => integral_nonneg (fun y => nn (x,y)))

def tiltedW (ν : ProbabilityMeasure ℝ) (hw : Weight ν) (α : ℝ) : ProbabilityMeasure ℝ := by
  refine ⟨(ν:Measure ℝ).tilted (fun z => α*z),isProbabilityMeasure_tilted ?_⟩
  obtain ⟨B,_,hb⟩ := hw.bounded
  refine (integrable_const (exp (|α| * B))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [hb] with z hz
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _))

theorem tilted_poly (ν : ProbabilityMeasure ℝ) (hw : Weight ν) (ac : (ν:Measure ℝ) ≪ volume) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ α : ℝ, ∀ a : Fin 6 → ℝ,
      ‖phi (tiltedW ν hw α : Measure ℝ) (phase a)‖ ≤
        exp (-max 0 (c*min 1 ((a 0)^2)-α^2)) := by
  obtain ⟨B,bp,hb⟩ := hw.bounded
  obtain ⟨d,dp,hd⟩ := poly_gap (ν:Measure ℝ) ac 6 (by decide)
  let c := min 1 (d / (2*exp (2*B)^2))
  have pos : 0 < c := by unfold c; positivity
  have small : c ≤ 1 := min_le_left ..
  refine ⟨c,pos,small,?_⟩
  intro α a
  let v := ‖phi (tiltedW ν hw α : Measure ℝ) (phase a)‖
  have vu : v ≤ 1 := char_le _ _
  refine le_trans ?_ (add_one_le_exp _)
  suffices h : c*min 1 (a 0^2)-α^2 ≤ 1-v by
    have e := max_le (sub_nonneg.mpr vu) h
    change v ≤ _
    linarith
  by_cases s : |α| ≤ 1
  · let g := fun z : ℝ => α*(max (-B) (min B z))
    have gm : Measurable g := by unfold g; fun_prop
    have gb (z : ℝ) : |g z| ≤ B := by
      unfold g; rw [abs_mul]
      refine (mul_le_mul s (abs_le.mpr ?_) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
      exact ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
    have eq : (rowTilt ν g gm gb : Measure ℝ) = (tiltedW ν hw α : Measure ℝ) := by
      apply tilted_congr
      filter_upwards [hb] with z hz
      simp only [g,min_eq_right (abs_le.mp hz).2,max_eq_right (abs_le.mp hz).1]
    have l := tilt_loss ν gm gb (f:=phase a) (by unfold phase;fun_prop)
    rw [eq] at l
    apply (sub_le_self _ (sq_nonneg α)).trans
    apply (mul_le_mul_of_nonneg_right (show c ≤ d/(2*exp (2*B)^2) from min_le_right ..)
       (by positivity : 0 ≤ min 1 (a 0^2))).trans
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    refine ((hd a 0).trans l).trans ?_
    change exp (2*B)^2 * (1-v^2) ≤ _
    nlinarith only [mul_nonneg (sq_nonneg (exp (2*B))) (sq_nonneg (1-v))]
  · have h := mul_le_mul small (min_le_left (1:ℝ) ((a 0)^2)) (by positivity) zero_le_one
    have q := pow_le_pow_left₀ zero_le_one (le_of_not_ge s) 2
    rw [sq_abs] at q
    linarith

end HD44.Six
