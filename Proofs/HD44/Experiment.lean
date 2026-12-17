import Wild45.Weights
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 1800000
variable {m n p k l : ℕ} {a b c s t u v x y z D M K L A B C δ η ρ κ : ℝ}

/- Exact raw-row experiment from Self_Normalized_Bootstrap lines 421--447,
with the standard Section 4 row and scalar definitions imported from Wild45. -/
def cubeRank {n p} (x : Rows n p) (t : ℝ) : ℝ := by
  classical
  let Z := gaussianReal 0 1
  exact if ∃ j, columnNorm x j = 0 then
    ((Measure.pi (fun _ : Fin p => Z)) {z | ∀ j, |z j| ≤ t}).toReal
  else
    ((Measure.pi (fun _ : Fin n => Z))
      {z | ∀ j, |(∑ i, z i * x i j) / columnNorm x j| ≤ t}).toReal

def rawRank {n p} [NeZero p] (x : Rows n p) : ℝ := cubeRank x (maximum .absolute x)

def runQuantile {n p} [NeZero p] (ν : ProbabilityMeasure ℝ)
    (x : Rows n p) (a : ℝ) : ℝ :=
  sInf {t | a ≤ ((Measure.pi (fun _ : Fin n => (ν : Measure ℝ)))
                        {w | rawRank (weighted x w) ≤ t}).toReal}

/-- Algorithm 6 with its two scalar laws supplied as arguments. -/
def twoRun {n p} [NeZero p] (ν₁ ν₂ : ProbabilityMeasure ℝ)
    (x : Rows n p) (a : ℝ) : Prop :=
  rawRank x ≤ (8 * runQuantile ν₁ x a - 5 * runQuantile ν₂ x a) / 3

/-- Unconditional coverage integrates over the same rows that fit the test. -/
def coverage {n p} (P : RowLaw p) (accept : Rows n p → ℝ → Prop) (a : ℝ) : ℝ :=
  ((Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))) {x | accept x a}).toReal

def uniformError {n p} (P : RowLaw p) (accept : Rows n p → ℝ → Prop) (η : ℝ) : ℝ :=
  sSup ((fun a => |coverage P accept a - a|) '' Set.Icc η (1-η))

def Dsize (n p : ℕ) := 1+log (n:ℝ)+log (p:ℝ)
def goalRate (n p : ℕ) := Dsize n p ^ 6 / (n:ℝ)^2
def widthScale (n p : ℕ) := Dsize n p ^ 6 / (n:ℝ)^3
abbrev method {n p : ℕ} [NeZero p] := @twoRun n p _ Wild45.W₁ Wild45.W₂

theorem size_lb [NeZero n] [NeZero p] : 1 ≤ Dsize n p :=
  (le_add_of_nonneg_right (log_natCast_nonneg n)).trans
    (le_add_of_nonneg_right (log_natCast_nonneg p))

theorem goal_pos [NeZero n] [NeZero p] : 0 < goalRate n p :=
  by
    have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    exact div_pos (pow_pos (zero_lt_one.trans_le (size_lb (n:=n) (p:=p))) _) (by positivity)

theorem cost_id [NeZero n] (p : ℕ) :
    n * widthScale n p = goalRate n p := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold widthScale goalRate;field_simp;ring

theorem small_sample [NeZero n] [NeZero p] (P : RowLaw p) (ep : 0 < η)
    (eu : η < 1/2) : uniformError P (method (n:=n)) η ≤ 1 := by
  apply csSup_le
  · exact ⟨_,η,⟨le_rfl,by linarith⟩,rfl⟩
  rintro _ ⟨a,ha,rfl⟩
  have low : 0 ≤ coverage P (method (n:=n)) a := measureReal_nonneg
  have high : coverage P (method (n:=n)) a ≤ 1 :=
    measureReal_le_one (μ:=sample P n) (s:={x | method x a})
  exact abs_le.mpr ⟨by linarith [ha.2],by linarith [ha.1]⟩

end HD44
