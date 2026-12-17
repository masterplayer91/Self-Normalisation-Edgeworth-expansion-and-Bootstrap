import HD44.GJetAxes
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

def lane4 (p : ℕ) : Fin 4 → Fin p → Params p := fun _ => v
def lane22 (p : ℕ) : Fin 4 → Fin p → Params p := ![v,v,w,w]
def lane6 (p : ℕ) : Fin 6 → Fin p → Params p :=
  ![v,v,fun i => (2:ℝ) • v i,w,w,fun i => (2:ℝ) • w i]

/-- Evaluated using only derivatives in the unconstrained variables (x,y,r).
The last direction differentiates r at the natural scale 1/q. -/
def atLevel (n : ℕ) [NeZero n] (D : Rows m p) (q α η T s : ℝ) (J : Fin p → ℝ)
    (hJ : ∀ j,0 ≤ J j) (L : Fin k → Fin p → Params p) (g : Params p × ℝ → ℝ) :=
  let cost := (axes q s L J hJ).cost (0,cut n D q α) k true
  Frame.loss (Winner.inverseCost η T) (cost (rankFn n D)) k * cost g

theorem resp_graph (n : ℕ) [NeZero n] (D : Rows m p) (q α : ℝ) (I : Finset (Fin p)) :
    response n D q α I = restrictGraph (cutSection n D q α) (direct D I) := by
  funext z
  simp only [response,probe_mass,one_smul]
  rfl

theorem bound4 (h : Central n D q η T α) (hi : I.card ≤ order n p)
    (s : ℝ) (hJ : ∀ j,0 ≤ J j) :
    (∑ t : Tuple p 4,price J t * |coef4 n D q α I t / s^4|) ≤
      atLevel n D q α η T s J hJ (lane4 p) (direct D I)/24 := by
  have a := axes_bound h hJ s (lane4 p) (direct_smooth h hi) le_rfl
  rw [←resp_graph] at a
  refine le_trans ?_ (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 24))
  rw [Finset.sum_div]
  apply sum_le_sum
  intro t _
  simp [coef4,lane4,List.ofFn_succ,abs_div]
  exact le_of_eq (by ring)

theorem bound33 (h : Central n D q η T α) (hi : I.card ≤ order n p)
    (s : ℝ) (hJ : ∀ j,0 ≤ J j) :
    (∑ t : Tuple p 6,price J t * |coef33 n D q α I t / s^6|) ≤
      atLevel n D q α η T s J hJ (lane6 p) (direct D I)/144 := by
  have a := axes_bound h hJ s (lane6 p) (direct_smooth h hi) le_rfl
  rw [←resp_graph] at a
  refine le_trans ?_ (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 144))
  rw [Finset.sum_div]
  apply sum_le_sum
  intro t _
  simp [coef33,lane6,List.ofFn_succ,abs_div]
  exact le_of_eq (by ring)

theorem bound22 (h : Central n Y q η T α) (hi : I.card ≤ order n p)
    (s : ℝ) (hJ : ∀ j,0 ≤ J j) :
    (∑ t : Tuple p 4,price J t * |coef22 Y q α I t / s^4|) ≤
      atLevel n Y q α η T s J hJ (lane22 p) (directDiag Y I)/8 := by
  have a := axes_bound h hJ s (lane22 p) (directDiag_smooth h hi) le_rfl
  have e : restrictGraph (cutSection n Y q α) (directDiag Y I) = liftDiag Y q α I := rfl
  rw [e] at a
  refine le_trans ?_ (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 8))
  rw [Finset.sum_div]
  apply sum_le_sum
  intro t _
  simp [coef22,lane22,List.ofFn_succ,abs_div]
  exact le_of_eq (by ring)

end HD44.Six.Counts.SparseRank.Tilt.Jet
