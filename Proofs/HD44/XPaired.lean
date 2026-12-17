import HD44.XRFace
import HD44.XHSummed
import HD44.XFFace
import HD44.XFPrefactor
import HD44.XTailInterface
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Osc.Cubic.Observed
open Uniform.Cubic (On selectSigns select_abs signDir extendI len pair)
open TrialPoly (Coord Arr entryD innerBall ball_meas)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {n p m k l : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C H G B Z E J : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {X : Rows n p} {s θ d z : Vec p} {x v : I → ℝ}
variable {ι : Type} [Fintype ι]

open TrialPoly (covar)
variable {α : Fin p → ℂ} {β : Slot p → ℂ} {j' : ι → Slot p} {w : ι → ℂ}


theorem pair_error {x c z w : ℂ} {k a b r : ℝ}
    (ko : 1 ≤ k) (rn : 0 ≤ r) (h : ‖x-w*c‖ ≤ ‖w‖*exp (a*k)*r)
    (hh : ‖c-z‖ ≤ exp (b*k)*r) :
    ‖x-w*z‖ ≤ ‖w‖*exp ((max a b+1)*k)*r := by
  have e : exp (a*k)+exp (b*k) ≤ exp ((max a b+1)*k) := by
    rw [add_mul,one_mul,exp_add]
    have p : 0 ≤ k := by linarith
    have t := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a b) p)
    have u := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right a b) p)
    refine (add_le_add t u).trans ?_
    rw [←mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp k]) (exp_pos _).le
  have d : ‖w*c-w*z‖ ≤ ‖w‖*(exp (b*k)*r) := by
    rw [←mul_sub,norm_mul]; exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h d).trans ?_)
  rw [←mul_assoc,←add_mul,←mul_add]
  gcongr

theorem paired_estimate (mn : 0 ≤ M) (ch : 3 ≤ C) (up : 3 ≤ U) :
    ∃ G : ℝ, 0 ≤ G ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    goalRate n p < τ → ∀ {P : RowLaw p} {F : Mat p} {q a : ℝ} {I : Finset (Fin p)}
      {θ d s : Vec p}, standardRows P → Sixth (P:Measure (Vec p)) M →
    I.Nonempty → I.card ≤ order n p → FaceBounds P n F q a θ d s C I.card →
    let α := numArg n (signDir s θ) (signDir s d)
    let f := faceCoef P n q a θ d
    let N := MarkLF.cutoff U I n
    let z := baseModel P n F q a θ d α
    ‖(finiteWave P n (signDir s θ) (signDir s d) f N +
       finiteWave P n (signDir (-s) θ) (signDir (-s) d) f N)/2 - carrierWave P n α*z‖ ≤
      ‖carrierWave P n α‖*exp (G*I.card)*goalRate n p ∧
    ‖z-1‖ ≤ exp (G*I.card)*eps n p^2 := by
  obtain ⟨B,bo,τ,tp,t⟩ := low_jets mn ch
  obtain ⟨A,an,δ,dp,l⟩ := sum_comparison mn ch up bo
  let J := 11*B^3+10*C+1
  refine ⟨max A J+1,by linarith [le_max_left A J],min 1 (min τ δ),by positivity,?_⟩
  intro n p _ _ hr P F q a I θ d s std mom ne io f α w N z
  obtain ⟨ho,ht,hd⟩ := (show goalRate n p < 1 ∧ goalRate n p < τ ∧ goalRate n p < δ by
    simpa only [lt_min_iff] using hr)
  have eu : eps n p ≤ 1 := by
    by_contra! h
    have r := one_le_pow₀ h.le (n:=4)
    rw [rate_eq] at r; exact (not_le.mpr ho) r
  have ko : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have low := t n p ht P std mom I ne io α f.num
  obtain ⟨r₁,r₂⟩ := replace_face (by linarith : 1 ≤ C) ko bo eu f low
  have r₃ := l n p hd P std mom I ne io (signDir s θ) (signDir s d) f.num low w f.mass
  have neg (v : Vec p) : signDir (-s) v = -signDir s v := by
    ext; simp [signDir]
  rw [neg,neg]
  refine ⟨pair_error ko goal_pos.le r₃ r₁,r₂.trans ?_⟩
  have h : J ≤ max A J+1 := by linarith [le_max_right A J]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg _))) (sq_nonneg _)

theorem angle_bound (P : RowLaw p) (s : Vec p) (κ : ℝ) (hx : x ∈ innerBall n I H) :
    On (canonicalTilt P I s κ x) I ∧
    ∑ j,canonicalTilt P I s κ x j^2 ≤ max 1 ((2/κ)^2*H^2)*(I.card*Dsize n p) := by
  obtain ⟨u,v⟩ := canonicalTilt_control P I s κ x
  have dn := zero_le_one.trans (size_lb (n:=n) (p:=p))
  have h : ∑ j : I,x j^2 ≤ H^2*(I.card*Dsize n p) := by
    rw [←Uniform.Cubic.len_sq]
    refine (pow_le_pow_left₀ (by unfold len; positivity) (show len I x ≤ _ from hx) 2).trans_eq ?_
    rw [mul_pow,mul_pow,sq_sqrt dn,sq_sqrt (by positivity : (0:ℝ) ≤ I.card),mul_assoc]
  refine ⟨u,v.trans ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_)⟩
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end HD44.Six.Counts.SparseRank.Pop
