import HD44.GJetLabels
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


theorem point_fourth_tensor (h : Central n D q η T α) (hi : I.card ≤ order n p)
    (x : Vec p) :
    |d4 n q α D (Osc.clip n x) I| ≤ major6 (incidence (coef4 n D q α I)) x := by
  rw [fourth_tensor h hi,major6,incidence_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro t _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (point_four n x t) (abs_nonneg _)

theorem point_paired_tensor (h : Central n D q η T α) (hi : I.card ≤ order n p)
    (x y : Vec p) :
    |d33 n q α D (Osc.clip n x) (Osc.clip n y) I| ≤
      major6 (incidence (coef33 n D q α I)) x + major6 (incidence (coef33 n D q α I)) y := by
  rw [paired_tensor h hi,major6,major6,incidence_apply,incidence_apply,←sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro t _
  rw [abs_mul,←mul_add]
  exact mul_le_mul_of_nonneg_left (point_six n x y t) (abs_nonneg _)

def popWeight (n : ℕ) (D : Rows m p) (q α : ℝ) (I : Finset (Fin p)) (j : Fin p) :=
  incidence (coef4 n D q α I) j + incidence (coef33 n D q α I) j

theorem pop_point (h : Central n D q η T α) (hi : I.card ≤ order n p)
    (x y : Vec p) :
    |d4 n q α D (Osc.clip n x) I + d4 n q α D (Osc.clip n y) I +
      d33 n q α D (Osc.clip n x) (Osc.clip n y) I| ≤
      major6 (popWeight n D q α I) x + major6 (popWeight n D q α I) y := by
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add
    (point_fourth_tensor h hi x) (point_fourth_tensor h hi y)))
    (point_paired_tensor h hi x y)).trans_eq ?_)
  simp only [major6,popWeight,add_mul,sum_add_distrib]
  ring

def massP (n : ℕ) (D : Rows m p) (q α : ℝ) (I : Finset (Fin p)) :=
  4*(∑ t,|coef4 n D q α I t|) + 6*(∑ t,|coef33 n D q α I t|)

theorem massP_eq (n : ℕ) (D : Rows m p) (q α : ℝ) (I : Finset (Fin p)) :
    ∑ j,popWeight n D q α I j = massP n D q α I := by
  simp [popWeight,sum_add_distrib,incidence_mass,massP]

theorem pop_raw (h : Central n (rowsOf F) q η T α) (hi : I.card ≤ order n p)
    (mom : Sixth (P:Measure (Vec p)) M) :
    |rawCorrection P n F q α I| ≤ (1+M) * massP n (rowsOf F) q α I := by
  obtain ⟨fi,gi⟩ := raw_integrable h P hi
  rw [←massP_eq]
  exact weighted_pair mom (fun j => add_nonneg (incidence_nonneg _ j) (incidence_nonneg _ j))
    fi gi (pop_point h hi)

theorem pop_tensor (h : Central n (rowsOf F) q η T α) (hi : I.card ≤ order n p)
    (mom : Sixth (P:Measure (Vec p)) M) :
    |popJet P n F q α I| ≤ (1+M) * massP n (rowsOf F) q α I / n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [pop_scale h P hi,abs_div,abs_of_pos np]
  exact div_le_div_of_nonneg_right (pop_raw h hi mom) np.le

theorem pop_jet_bound (h : Central n (rowsOf F) q η T α)
    (mom : Sixth (P:Measure (Vec p)) M) (rs : goalRate n p ≤ 1)
    (mass : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      (1+M)*massP n (rowsOf F) q α I ≤ Dsize n p^3 * cover (table F q) (B/2) I) :
    JetBound n F q B (goalRate n p) (fun _ => 0) (popJet P n F q α) :=
  (pop_size_iff h P rs).mpr (fun I ne hi => (pop_raw h hi mom).trans (mass I ne hi))

end HD44.Six.Counts.SparseRank.Tilt.Jet
