import HD44.GJetLevel
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable [NeZero m] [NeZero n] [NeZero p]


variable {L : Fin k → Fin p → Params p} {J : Fin p → ℝ} {s : ℝ}

/-- Fixed-level Gaussian mass for the population probe. The first and second
terms recover D² and D³ respectively on returning to unscaled coordinates. -/
def fixedPopulation (n : ℕ) [NeZero n] (D : Rows m p) (q α η T : ℝ) (I : Finset (Fin p)) :=
  let c := √(Dsize n p)
  4*(atLevel n D q α η T c (fun _ => 0) (fun _ => le_rfl) (lane4 p) (direct D I)/24) +
  6*(atLevel n D q α η T c (fun _ => 0) (fun _ => le_rfl) (lane6 p) (direct D I)/144)

theorem unscaled {ι : Type} [Fintype ι] {s H : ℝ} (c : ι → ℝ)
    (sp : 0 < s) (hs : s^k ≤ Dsize n p^3)
    (h : (∑ t,|c t / s^k|) ≤ H) :
    (∑ t,|c t|) ≤ Dsize n p^3 * H := by
  have hp : 0 < s^k := by positivity
  have hh : 0 ≤ H := (sum_nonneg fun _ _ => abs_nonneg _).trans h
  simp only [abs_div,abs_of_pos hp,←Finset.sum_div] at h
  exact ((div_le_iff₀ hp).mp h).trans
    ((mul_le_mul_of_nonneg_left hs hh).trans_eq (mul_comm _ _))

theorem pop_fixed_mass (h : Central n D q η T α) (hi : I.card ≤ order n p) :
    massP n D q α I ≤ Dsize n p^3 * fixedPopulation n D q α η T I := by
  have hd := size_lb (n:=n) (p:=p)
  have hp : 0 < Dsize n p := zero_lt_one.trans_le hd
  have sp := Real.sqrt_pos.mpr hp
  have hs : √(Dsize n p)^6 = Dsize n p^3 := by
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,Real.sq_sqrt hp.le]
  have hl : √(Dsize n p)^4 ≤ Dsize n p^3 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hp.le]
    exact pow_le_pow_right₀ hd (by decide)
  have u := bound4 h hi (J:=fun _ => 0) (fun _ => le_rfl) (s:=√(Dsize n p))
  have v := bound33 h hi (J:=fun _ => 0) (fun _ => le_rfl) (s:=√(Dsize n p))
  simp only [price,sum_const_zero,add_zero,one_mul] at u v
  have a := unscaled (coef4 n D q α I) sp hl u
  have b := unscaled (coef33 n D q α I) sp hs.le v
  exact (add_le_add (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 6))).trans_eq
      (by unfold fixedPopulation; ring)

theorem pop_fixed_bound (mn : 0 ≤ M) (h : Central n (rowsOf F) q η T α)
    (mom : Sixth (P:Measure (Vec p)) M) (rs : goalRate n p ≤ 1)
    (hc : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      (1+M)*fixedPopulation n (rowsOf F) q α η T I ≤ cover (table F q) (B/2) I) :
    JetBound n F q B (goalRate n p) (fun _ => 0) (popJet P n F q α) := by
  apply pop_jet_bound h mom rs
  intro I ne hi
  refine (mul_le_mul_of_nonneg_left (pop_fixed_mass h hi)
    (add_nonneg zero_le_one mn)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc I ne hi)
    (pow_nonneg (zero_le_one.trans size_lb) _)

end HD44.Six.Counts.SparseRank.Tilt.Jet
