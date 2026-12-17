import HD44.BlockAverage
import HD44.DilatedPhase
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Accept
open Mill Window
open Wild45 (phi)
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {Q : Fin n → ProbabilityMeasure E} {G : Fin n → Set E} {S : Finset (Fin n)}
open scoped Classical

theorem after_draw {A : Set E} (ma : MeasurableSet A) {x : E} (hx : x ∈ A)
    {f : E → ℝ} (mf : Measurable f) :
    1-‖phi μ f‖^2 ≤ 1-‖phi μ (fun y => f (draw A x y))‖^2 + 4*μ.real Aᶜ := by
  have mg : Measurable (fun y => f (draw A x y)) :=
    mf.comp ((draw_m ma).comp ((measurable_const (a:=x)).prodMk measurable_id))
  have hi : Integrable (Aᶜ.indicator (fun _ => (2:ℝ))) μ :=
    (integrable_const _).indicator ma.compl
  have v : ‖phi μ f - phi μ (fun y => f (draw A x y))‖ ≤ 2*μ.real Aᶜ := by
    change ‖(∫ y,wave (f y) ∂μ) - (∫ y,wave (f (draw A x y)) ∂μ)‖ ≤ _
    rw [←integral_sub (Osc.wave_int μ mf) (Osc.wave_int μ mg)]
    refine (norm_integral_le_of_norm_le hi (ae_of_all μ ?_)).trans ?_
    · intro y
      by_cases h : y ∈ A
      · simp [draw,hx,h]
      rw [Set.indicator_of_mem (show y ∈ Aᶜ from h)]
      exact (norm_sub_le _ _).trans (by simp only [wave_norm];norm_num)
    · rw [integral_indicator ma.compl,setIntegral_const,smul_eq_mul,mul_comm]
  let g := fun y => f (draw A x y)
  have a := (abs_norm_sub_norm_le _ _).trans v
  have h := add_le_add (char_le μ f) (char_le μ g)
  have m := mul_le_mul_of_nonneg_right (neg_le_abs (‖phi μ f‖-‖phi μ g‖))
    (add_nonneg (norm_nonneg (phi μ f)) (norm_nonneg (phi μ g)))
  linarith only [m,mul_le_mul_of_nonneg_right h (abs_nonneg (‖phi μ f‖-‖phi μ g‖)),a]

end Accept
namespace Osc
open Mill Window Accept
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ} {α : Index p → ℝ}

def speed (b ρ T : ℝ) := min 1 (lossRate b ρ T/8)
def speedAt (n : ℕ) (b ρ T t : ℝ) := speed b ρ T * min 1 (t^2/n)
theorem speed_pos (T : ℝ) (bp : 0 < b) (ru : ρ < 1) : 0 < speed b ρ T :=
  lt_min zero_lt_one (div_pos (loss_pos T bp ru) (by norm_num))
theorem speed_range (n : ℕ) (T t : ℝ) (bp : 0 < b) (ru : ρ < 1) :
    0 ≤ speedAt n b ρ T t ∧ speedAt n b ρ T t ≤ 1 := by
  have v := (speed_pos T bp ru).le
  exact ⟨mul_nonneg v (by positivity),
    (mul_le_of_le_one_right v (min_le_left _ _)).trans (min_le_left _ _)⟩

theorem after_selection (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < room M H T b ρ)
    (ac : mass n α ≤ H) (en : signal n α)
    (lo : 1 ≤ |t|) (hi : |t| ≤ lastFrequency (goalRate n p/q))
    {g : Vec p → ℝ} (gm : Measurable g) (gb : ∀ x,|g x| ≤ T)
    {G : Set (Vec p)} (mG : MeasurableSet G) {x : Vec p} (hx : x ∈ G)
    (rare : ((P:Measure (Vec p)).tilted g).real Gᶜ ≤ lossRate b ρ T / 4) :
    ‖phi ((P:Measure (Vec p)).tilted g)
       (fun y => testPhase n α t (draw G x y))‖ ≤ exp (-speedAt n b ρ T t) := by
  let ν := (P:Measure (Vec p)).tilted g
  haveI : IsProbabilityMeasure ν := (rowTilt P g gm gb).prop
  obtain ⟨m,lb,ub,cost⟩ := choose_multiple lo n
  have h := high_deficit mn hn bp ru law loc small ac en lb
    (ub.imp_left (fun l => l.trans hi)) gm gb
  have w := after_draw (μ:=ν) mG hx (f:=testPhase n α (m*t))
    (measurable_const.mul ((poly_meas α).comp clip_meas))
  let f := fun y => testPhase n α t (draw G x y)
  have fm : Measurable f := measurable_const.mul ((poly_meas α).comp
    (clip_meas.comp ((draw_m mG).comp ((measurable_const (a:=x)).prodMk measurable_id))))
  have z := characteristic_deficit_dilation ν f fm m
  have eq : (fun y => testPhase n α (m*t) (draw G x y)) = fun y => (m:ℝ)*f y := by
    funext y;unfold f testPhase;ring
  rw [eq] at w
  have b₁ : lossRate b ρ T ≤ (m:ℝ)^2 * (1-‖phi ν f‖^2) := by
    change 2 * lossRate b ρ T ≤ 1 - ‖phi ν _‖^2 at h
    change ν.real Gᶜ ≤ _ at rare
    linarith only [h,w,z,rare]
  have nn : 0 ≤ 1-‖phi ν f‖^2 := by nlinarith [char_le ν f,norm_nonneg (phi ν f)]
  have step := mul_le_mul_of_nonneg_left cost nn
  have dn : 0 ≤ min 1 (t^2/n) := by positivity
  have e := mul_le_mul_of_nonneg_right
    (show speed b ρ T ≤ lossRate b ρ T/8 from min_le_right _ _) dn
  have a := mul_le_mul_of_nonneg_right b₁ dn
  change ‖phi ν f‖ ≤ _
  unfold speedAt
  linarith only [step,e,a,sq_nonneg (1-‖phi ν f‖),
    add_one_le_exp (-(speed b ρ T*min 1 (t^2/n)))]
end Osc
end HD44.Six
