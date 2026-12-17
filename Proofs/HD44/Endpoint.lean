import HD44.Experiment
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 1800000
variable {m n p k l : ℕ} {a b c s t u v x y z D M K L A B C δ η ρ κ : ℝ}

variable [NeZero p]
def fit (ν : ProbabilityMeasure ℝ) (x : Rows n p) (b : ℝ) :=
  (sample ν n).real {w | rawRank (weighted x w) ≤ b}

theorem monotone_fit (ν : ProbabilityMeasure ℝ) (x : Rows n p) :
    Monotone (fit ν x) :=
  fun _ _ h => measureReal_mono (fun _ hw => le_trans hw h)

theorem quantile_interval (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (lo : fit ν x (c-s) < a) (hi : a ≤ fit ν x (c+s)) :
    |runQuantile ν x a - c| ≤ s := by
  let S := {t | a ≤ fit ν x t}
  have lb : ∀ t ∈ S, c-s ≤ t := by
    intro t ht
    exact le_of_not_gt fun h => (not_le.mpr lo) (le_trans ht (monotone_fit ν x h.le))
  have low : c-s ≤ sInf S := le_csInf ⟨c+s,hi⟩ lb
  have high : sInf S ≤ c+s := csInf_le ⟨c-s,lb⟩ hi
  change |sInf S - c| ≤ s
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Only two evaluations of each fitted rank distribution are required.
The approximation is allowed to depend on the observations. -/
def LocalFit (ν : ProbabilityMeasure ℝ) (x : Rows n p) (a h w : ℝ) : Prop :=
  ∀ t ∈ ({a-h-2*w,a-h+2*w} : Set ℝ), |fit ν x t - (t+h)| ≤ w

theorem inversion (ν : ProbabilityMeasure ℝ) (x : Rows n p) {h w : ℝ}
    (wp : 0 < w) (m : LocalFit ν x a h w) :
    |runQuantile ν x a - (a-h)| ≤ 2*w := by
  apply quantile_interval
  · linarith [(abs_le.mp (m (a-h-2*w) (by simp))).2]
  · linarith [(abs_le.mp (m (a-h+2*w) (by simp))).1]

def calibrated (x : Rows n p) (a : ℝ) :=
  (8*runQuantile Wild45.W₁ x a-5*runQuantile Wild45.W₂ x a)/3

def paired (x : Rows n p) (a h g w : ℝ) : Prop :=
  LocalFit Wild45.W₁ x a (h+(Wild45.raw Wild45.W₁ 4-1)*g) w ∧
  LocalFit Wild45.W₂ x a (h+(Wild45.raw Wild45.W₂ 4-1)*g) w

theorem cancel (x : Rows n p) {h g w : ℝ} (wp : 0 < w) (m : paired x a h g w) :
    |calibrated x a - (a-h)| ≤ 9*w := by
  have p := abs_le.mp (inversion _ _ wp m.1)
  have q := abs_le.mp (inversion _ _ wp m.2)
  obtain ⟨m₁,m₂,_,_⟩ := Wild45.actual_moments
  rw [m₁] at p
  rw [m₂] at q
  unfold calibrated
  apply abs_le.mpr
  constructor <;> linarith

theorem decide_off (x : Rows n p) {h g w : ℝ} (wp : 0 < w)
    (m : paired x a h g w) (away : 9*w < |rawRank x - (a-h)|) :
    method x a ↔ rawRank x + h ≤ a := by
  change rawRank x ≤ calibrated x a ↔ _
  obtain ⟨p,q⟩ := abs_le.mp (cancel x wp m)
  rcases lt_abs.mp away with e|e
  · exact iff_of_false (by linarith) (by linarith)
  · exact iff_of_true (by linarith) (by linarith)

end HD44
