import HD44.RScoreAll
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
namespace Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Steps
open Winner (dot freq)
open scoped Classical
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T b r a : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y D : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}
variable {I : Finset (Fin p)} {x₀ : Arr p} {F : Mat p} {ρ K H : ℝ}
open scoped ContDiff

def liftRow (L : Tilt.Jet.Controlled D I b) (q : ℝ) (i : Fin p) :=
  (columnNorm D i / q) • L.map (fun k => if k=i then 1 else 0)

def bumpEntry (Y D : Rows n p) (x₀ : Arr p) (r q : ℝ) (u : Spec p) (i j : Fin p) :=
  q^2 * bump Y D x₀ r u i j / (columnNorm D i * columnNorm D j)

def stretched (n p : ℕ) [NeZero n] (q : ℝ) (i : Option (Coord p)) : Spec p :=
  match i with
  | none => (0, q⁻¹)
  | some a => ((Dsize n p / q^2) • basisVec a,0)

theorem liftRow_zero (L : Tilt.Jet.Controlled D I b) (q : ℝ) {i : Fin p} (hi : i ∉ I) :
    liftRow L q i = 0 := by
  let a : Vec p := fun k => if k=i then 1 else 0
  have h : dot (L.map a) (L.map a) ≤ 0 := by
    refine (L.bound a).trans_eq ?_
    rw [sum_eq_zero,mul_zero]
    intro j hj
    simp [a,show j ≠ i by rintro rfl;exact hi hj]
  have e : L.map a = 0 := by
    funext j
    have v := (single_le_sum (s:=univ) (f:=fun k => (L.map a k)*(L.map a k))
      (fun k _ => mul_self_nonneg _) (mem_univ j)).trans h
    change (L.map a) j = 0
    nlinarith
  exact (congrArg (fun w : Vec n => (columnNorm D i / q) • w) e).trans (smul_zero _)

theorem liftRow_bound (L : Tilt.Jet.Controlled D I b) (q : ℝ) (sd : safe D) {i : Fin p}
    (hi : i ∈ I) : dot (liftRow L q i) (liftRow L q i) ≤ b/q^2 := by
  let a : Vec p := fun k => if k=i then 1 else 0
  have id : dot (liftRow L q i) (liftRow L q i) =
      (columnNorm D i / q)^2 * dot (L.map a) (L.map a) := by
    simp only [dot,liftRow,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun j _ => by dsimp only [a];ring
  rw [id]
  refine (mul_le_mul_of_nonneg_left (L.bound a) (sq_nonneg _)).trans_eq ?_
  rw [sum_eq_single_of_mem i hi (by intro k _ h; simp [a,h])]
  simp only [a,if_true,div_pow]
  have ne := sd i
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  field_simp
  rw [mul_comm (q^2),mul_div_mul_left _ _ (pow_ne_zero 2 ne)]

end Counts.SparseRank.TrialPoly
end HD44.Six
