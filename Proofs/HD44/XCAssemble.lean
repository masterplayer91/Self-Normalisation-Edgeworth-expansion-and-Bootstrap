import HD44.XCCenter
import HD44.XCPure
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

theorem base_mass (ap : 0 ≤ A) (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (std : standardRows P) (fac : Factor P F) (loc : Location n p q T)
    (h : Tilt.Central n (√(n:ℝ) • rowsOf F) q η T a)
    (good : GoodPath n (movingFace P n q a j) (covDelta P n) A) :
    q * |baseLevel P n q a j - cut n (rowsOf F) q (a - tally n (popJet P n F q a))| ≤
      (√T*(4*M)*A) * goalRate n p := by
  have gp := goal_pos (n:=n) (p:=p)
  have x (s : Slot p) : |covDelta P n s| ≤ goalRate n p * (4*M) := by
    cases s with
    | cov i j => simpa [covDelta,isCov] using cov_delta (n:=n) mn mom i j
    | _ => simp [covDelta,isCov]; positivity
  have v := first_shift ap (by positivity) x good (show 0 ≤ 3 by decide)
  simp only [entryD,iteratedFDeriv_zero_apply,moving_population std fac h,
    sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_smul] at v
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have tn := zero_le_one.trans loc.Ap
  have hq : q ≤ √T * √(Dsize n p) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt tn,sq_sqrt dp.le]
    exact loc.up
  refine (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left v (sqrt_nonneg T)).trans_eq (by ring)

def chartPrice (A T M η : ℝ) :=
  max (max (1+4*M) A) (max (max (√T*(4*M)*A) ((1+4*M)^2*A + (1+4*M)*A))
    (max ((1+4*M)*A) (Winner.span η T)))

theorem assemble_bounds (ap : 0 ≤ A) (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (pos : located p q η (stepSize η) K) (ac : a ∈ Set.Icc η (1-η))
    (tiny : T*widthGram n p M 4 ≤ stepSize η/4)
    (rs : goalRate n p < window η M K T κ) (good : PathBounds P n q a η T A) :
    ChartBounds P n F q a (chartPrice A T M η) ∧
    padded η (a - tally n (popJet P n F q a)) ∧
    |q * (cut n (rowsOf F) q (a - tally n (popJet P n F q a))-q)| ≤ chartPrice A T M η := by
  have sm := (regime mn kp (lt_min_iff.mp rs).1).small
  have cl : withinChart P n M (gram (√(n:ℝ) • rowsOf F)) := by
    rw [←pop_scatter fac]
    simpa only [path_zero] using shift_close mn law.mom sm (shift_cov P n)
      (show (0:ℝ) ∈ unitSeg from ⟨le_rfl,zero_le_one⟩)
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have h := central_chart mn ep kp ku law loc pos tiny rs cl pa
  have pad := good.pad _ (shift_cov P n)
  rw [correction_population fac h] at pad
  have full (j : Fin p) : GoodPath n (movingFace P n q a j) (Osc.Cubic.Observed.delta P n) A :=
    fun t ht => good.bounds _ (shift_full P n) t ht j
  refine ⟨⟨?_,?_,?_,?_⟩,pad,?_⟩
  · intro j
    have gb : GoodPath n (movingFace P n q a j) (covDelta P n) A :=
      fun t ht => good.bounds _ (shift_cov P n) t ht j
    refine (base_mass ap mn law.mom law.std fac loc h gb).trans
      (mul_le_mul_of_nonneg_right ?_ goal_pos.le)
    unfold chartPrice
    exact le_sup_of_le_right (le_sup_of_le_left (le_max_left _ _))
  · intro j k lo hi
    obtain _|k := k
    · omega
    have b := (full j 1 ⟨zero_le_one,le_rfl⟩).2 k (by omega)
    rw [path_one] at b
    exact b.trans (le_sup_of_le_left (le_max_right _ _))
  · intro j k _ hi
    refine (pure_mass ap mn law.mom sm.le fac hi (full j)).trans
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    unfold chartPrice
    exact le_sup_of_le_right (le_sup_of_le_left (le_max_right _ _))
  · intro j k _ hi
    refine (third_mass ap mn law.mom sm.le hi (full j)).trans
      (mul_le_mul_of_nonneg_right ?_ eps_pos.le)
    unfold chartPrice
    exact le_sup_of_le_right (le_sup_of_le_right (le_max_left _ _))
  · have h' := central_chart mn ep kp ku law loc pos tiny rs cl pad
    have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    have qt := h'.interior.le
    have hh := (mul_le_mul_of_nonneg_left qt (sub_nonneg.mpr qt)).trans
      (h'.gate.range qt h'.high)
    rw [cut_scaled n (sqrt_pos.mpr np)] at hh qt
    rw [mul_comm,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr qt) loc.sp.le)]
    unfold chartPrice
    exact hh.trans (le_sup_of_le_right (le_sup_of_le_right (le_max_right _ _)))

end HD44.Six.Counts.SparseRank.Pop
