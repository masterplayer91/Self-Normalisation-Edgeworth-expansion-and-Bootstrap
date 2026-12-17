import HD44.XFCfg
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Osc Osc.Retain
open Uniform.Cubic (On len extendI)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Annulus
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {b ρ M K κ E G L N A B t u a C q c T R H : ℝ}
variable {I : Finset (Fin p)} {θ z s : Vec p}
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f g : Ω → ℂ}

open Correction Osc.Cubic.Observed
open Uniform.Cubic (cutoff_log small_order scale_sq signDir pair outside)
variable {U : ℝ}
variable {d : Vec p} {F : Fin p → Osc.Cubic p} {v : I → ℝ}
variable {w : Tuple p → ℂ} {J δ m : ℝ} {D : Set (Rows n p)}
open Uniform.Cubic (contract contract_le l1_tilt dir_l1_general inside)

end Annulus
open Annulus Correction Osc.Cubic.Observed
open Uniform.Cubic (signDir)
variable {M b ρ A C L E U : ℝ}

/-- The population transform is uniformly approximated on the low-frequency ball
by the finite marked wave. On the portion outside the smaller inner ball, the
transform itself is exponentially small. All chart constants are chosen before
the final small-rate threshold, and the radius is independent of the chart. -/
theorem observed_waves (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1) (an : 1 ≤ A)
    (cn : 1 ≤ C) (ln : 0 ≤ L) (en : 0 ≤ E) (up : 3 ≤ U) (κ K : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ G₀ : ℝ, 0 ≤ G₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ {P : RowLaw p} {q a T J G c : ℝ} {f : Fin p → Osc.Cubic p}
      {I : Finset (Fin p)} {s θ : Vec p} {v : I → ℝ},
    Laws P M κ K b ρ → 0 < c → c ≤ c₀ → G₀ ≤ G →
    ObservedReady P n q a A R T κ J c L G f →
    (∀ j, ∑ g, |jets n (movingFace P n q a j) g| ≤ C) →
    I.Nonempty → I.card ≤ order n p → (∀ j,|s j|=1) → On θ I →
    ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) → v ∈ (Uniform.Cubic.outside n I c)ᶜ →
    let W := Retain.transform P (polynomials P n q a) (baseLevel P n q a)
      (region n f R) s θ I v
    let T := finiteWave P n (signDir s θ) (signDir s (extendI I v))
      (faceCoef P n q a θ (extendI I v)) (MarkLF.cutoff U I n)
    ‖W-T‖ ≤ exp (-E*((I.card:ℝ)*Dsize n p)) ∧
      (v ∉ TrialPoly.innerBall n I H₀ → ‖W‖ ≤ exp (-E*((I.card:ℝ)*Dsize n p))) := by
  let B := E+1+1+(10+cost M K L)
  have bn : 0 ≤ B := by
    unfold B cost
    linarith only [en,mn,tiltPrice_nn M K L]
  obtain ⟨δ,dp,du,ds,dr⟩ := delta_choice up bn
  obtain ⟨H,hp,bill⟩ := price_choice mn bp ru en up K L
  have cp := zero_lt_one.trans_le cn
  have rp : 0 < Annulus.radius B := by unfold Annulus.radius;linarith
  refine ⟨min 1 (δ/(2*C)),by positivity,H,zero_lt_one.trans_le hp,
    E+1+1+Annulus.radius B,by positivity,?_⟩
  intro R rn
  obtain ⟨τ,tn,u⟩ := large_dim mn bp ru A R H K L C δ
  refine ⟨τ,tn,?_⟩
  intro n p _ _ rt P q a T J G c f I s θ v law cpos cs gp ready ca ne ko ss ht tp hv W V
  obtain ⟨lg,gu,tl,tl',sm,hd,ps,hs,dl⟩ := u n p rt
  obtain ⟨c1,cs'⟩ := le_min_iff.mp cs
  have ma := mass_outer cn cpos ln ht tp hv ca dp cs' dl
  let m := (I.card:ℝ)*Dsize n p
  have mp : 1 ≤ m := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast ne.card_pos) size_lb
  have eq : ‖W-V‖ ≤ exp (-(E+1)*m) :=
    signed_compare law mn an rn ln ready lg ko ne ht tp ss tl hs up bn dp.le ds dr ma le_rfl gp rfl
  refine ⟨eq.trans (exp_le_exp.mpr (by change -(E+1)*m ≤ -E*m; linarith only [mp])),?_⟩
  intro lo
  have hi := freq_cap c1 (Uniform.Cubic.small_order lg ko).2.2.1 hv gu
  obtain ⟨a,b⟩ := sign_tilt ss ht tp
  have vi : ‖V‖ ≤ exp (-(E+1)*m) :=
    finite_bound up ne (ma.trans (mul_le_of_le_one_left (zero_le_one.trans mp) du))
      (fun _ => mark_bound law mn bp ru ready.1 lg ko a b ln tl' up ss ps sm hp hd bill ne lo hi _)
  exact (show ‖W‖ ≤ ‖W-V‖+‖V‖ by simpa only [sub_add_cancel] using norm_add_le (W-V) V).trans
    ((add_le_add eq vi).trans (exp_two mp E))
namespace Annulus

end Annulus
end HD44.Six.Counts.SparseRank.Pop
