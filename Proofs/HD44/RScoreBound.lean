import HD44.RScoreLog
import HD44.RMomentMajor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet.Score
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Winner (dot freq likelihood translated_mass)
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)}
variable {l t q η T α M κ K c b B C A H : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : V → ℝ} {x : V} {vs : List V}
variable {θ : V → Directions m} {z : Space m} {S : Set (Vec m)}

theorem triple_sum {g : Fin 3 → ℝ} (h : ∀ i, |g i| ≤ H) :
    |∑ i,g i| ≤ 3*H := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
  simp

theorem log_bound (sm : ContDiffAt ℝ ∞ θ x) (cost : rowsSmall θ x vs A)
    (len : vs.length ≤ 6) (an : 0 ≤ A) (hn : 0 ≤ H)
    (w : ∀ i,|weight i z| ≤ H)
    (pr : ∀ i,|dot (row θ x vs i) z.2.2| ≤ H) :
    |jet vs (logLike θ z) x| ≤ (3 + 288*A)*H^2 := by
  rw [log_jet sm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h : |(-1/2:ℝ)| = 1/2 := by norm_num
  rw [h]
  refine (add_le_add (triple_sum (H:=H^2) ?_) (mul_le_mul_of_nonneg_left
    (triple_sum (H:=3*(H^2*(64*A))) ?_) (by norm_num : (0:ℝ) ≤ 1/2))).trans_eq (by ring)
  · intro i
    rw [abs_mul,sq]
    exact mul_le_mul (w i) (pr i) (abs_nonneg _) hn
  · intro i
    apply triple_sum
    intro j
    rw [abs_mul,abs_mul,sq]
    exact mul_le_mul (mul_le_mul (w i) (w j) (abs_nonneg _) hn)
      (pair_bound sm cost len an i j) (abs_nonneg _) (mul_nonneg hn hn)

def root (θ : V → Directions m) (x : V) (vs : List V) (z : Space m) :=
  major θ x vs z ^ ((12:ℝ)⁻¹)

theorem unit_major (θ : V → Directions m) (x : V) (vs : List V) (z : Space m) :
    1 ≤ major θ x vs z := le_add_of_nonneg_right (by positivity)

theorem unit_root (θ : V → Directions m) (x : V) (vs : List V) (z : Space m) :
    1 ≤ root θ x vs z := Real.one_le_rpow (unit_major θ x vs z) (by norm_num)

theorem root_eq (θ : V → Directions m) (x : V) (vs : List V) (z : Space m) :
    root θ x vs z ^ 12 = major θ x vs z := by
  rw [root,←Real.rpow_mul_natCast (zero_le_one.trans (unit_major θ x vs z))]
  norm_num

theorem under_root (θ : V → Directions m) (x : V) (z : Space m)
    {ws : List V} (l : ws.Sublist vs) (i : Fin 3) :
    |weight i z| ≤ root θ x vs z ∧ |dot (row θ x ws i) z.2.2| ≤ root θ x vs z := by
  let f := fun (us : List V) (j : Fin 3) =>
    |weight j z|^12 + |dot (row θ x us j) z.2.2|^12
  have u : f ws i ≤ ∑ us ∈ vs.sublists.toFinset,∑ j,f us j :=
    (single_le_sum (s:=univ) (f:=f ws) (fun _ _ => by unfold f;positivity) (mem_univ i)).trans
      (single_le_sum (f:=fun us => ∑ j,f us j) (fun _ _ => by unfold f;positivity)
        (List.mem_toFinset.mpr (List.mem_sublists.mpr l)))
  have b : f ws i ≤ root θ x vs z ^12 :=
    (u.trans (le_add_of_nonneg_left zero_le_one)).trans_eq (root_eq θ x vs z).symm
  have a := zero_le_one.trans (unit_root θ x vs z)
  exact ⟨(pow_le_pow_iff_left₀ (abs_nonneg _) a (by decide : (12:ℕ) ≠ 0)).mp
      ((le_add_of_nonneg_right (by positivity)).trans b),
    (pow_le_pow_iff_left₀ (abs_nonneg _) a (by decide : (12:ℕ) ≠ 0)).mp
      ((le_add_of_nonneg_left (by positivity)).trans b)⟩

end HD44.Six.Counts.SparseRank.Tilt.Jet.Score
