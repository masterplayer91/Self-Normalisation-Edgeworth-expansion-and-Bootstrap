import HD44.XCComplete
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}


open TrialPoly (entryD basisVec covar)
variable {ι : Type} [Fintype ι] {f : (Slot p → ℝ) → ℝ}

theorem cut_diff (std : standardRows P) (fac : Factor P F) (loc : Location n p q T)
    (r : ChartBounds P n F q a R)
    (h : √(Dsize n p) * (∑ u : Fin 0 → Coord p,
      |entryD (movingFace P n q a 0) 0 0 (covWord u) - entryD (chart n F q a 0) 0 0 u|) ≤
      A * eps n p ^ 2)
    (rp : 0 ≤ R) (rs : goalRate n p ≤ 1) :
    q * |cut n (rowsOf F) q (a - tally n (popJet P n F q a)) - cut n (rowsOf F) q a| ≤
      (R+√T*A) * eps n p ^ 2 := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have tn := zero_le_one.trans loc.Ap
  have hq : q ≤ √T * √(Dsize n p) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt tn,sq_sqrt dp.le]
    exact loc.up
  have e : goalRate n p ≤ eps n p ^ 2 := by
    rw [←rate_eq]
    exact pow_le_pow_of_le_one eps_pos.le (eps_le rs) (by decide)
  simp only [entryD,iteratedFDeriv_zero_apply,chart_center n std fac,
    sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_smul] at h
  apply (mul_le_mul_of_nonneg_left
    (abs_sub_le _ (baseLevel P n q a 0) _) loc.sp.le).trans
  rw [mul_add,add_mul,abs_sub_comm _ (baseLevel P n q a 0)]
  refine add_le_add ((r.base 0).trans (mul_le_mul_of_nonneg_left e rp)) ?_
  refine (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sqrt_nonneg T)

theorem chart_cut_bounds (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K) (b ρ : ℝ) :
    let T := locationCost η K
    ∃ A : ℝ, 1+4*M ≤ A ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
          q * |cut n (rowsOf F) q (a - tally n (popJet P n F q a)) - cut n (rowsOf F) q a| ≤
            A * eps n p ^ 2 := by
  let T := locationCost η K
  obtain ⟨A,ap,τ,tp,h⟩ := path_bounds ep mn kp ku (zero_lt_one.trans_le (one_location ep K)) b ρ
  obtain ⟨R,rp,τ',tp',h'⟩ := chart_bounds ep mn kp ku b ρ
  have an := zero_le_one.trans ap
  refine ⟨R+√T*((1+4*M)^2*A+(1+4*M)*A),
    rp.trans (le_add_of_nonneg_right (by positivity)),min τ τ',lt_min tp tp',?_⟩
  intro n p hn hp rate rs P law a ac q loc lo pos F fac
  obtain ⟨rt,rr⟩ := lt_min_iff.mp rate
  have sm := (regime mn kp (lt_min_iff.mp rs).1).small.le
  have full := h n p rt P law a ac q loc pos F fac
  have g := (h' n p rr rs P law a ac q loc lo pos F fac).1
  apply cut_diff law.std fac loc g _ (by linarith) sm
  exact pure_mass an mn law.mom sm fac (by decide)
    (fun t ht => full.bounds _ (shift_full P n) t ht 0)

end HD44.Six.Counts.SparseRank.Pop
