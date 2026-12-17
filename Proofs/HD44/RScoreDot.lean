import HD44.RScorePower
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

def row (θ : V → Directions m) (x : V) (vs : List V) (i : Fin 3) : Vec m :=
  fun j => jet vs (fun y => θ y i j) x

def rowsSmall (θ : V → Directions m) (x : V) (vs : List V) (A : ℝ) :=
  ∀ ws : List V, ws.Sublist vs → ∀ i, dot (row θ x ws i) (row θ x ws i) ≤ A

theorem cross_dot {a b : Vec m} (ha : dot a a ≤ A) (hb : dot b b ≤ A) :
    |dot a b| ≤ A := by
  have tr : dot (a+b) (a+b) = dot a a + 2*dot a b + dot b b := by
    simp only [dot,Pi.add_apply,mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intros;ring
  have tr' : dot (a-b) (a-b) = dot a a - 2*dot a b + dot b b := by
    simp only [dot,Pi.sub_apply,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl; intros;ring
  rw [abs_le]
  constructor <;> linarith [Tilt.dot_pos (a+b),Tilt.dot_pos (a-b)]

theorem theta_coord (sm : ContDiffAt ℝ ∞ θ x) (i : Fin 3) (j : Fin m) :
    ContDiffAt ℝ ∞ (fun y => θ y i j) x :=
  contDiffAt_pi.mp (contDiffAt_pi.mp sm i) j

theorem project (sm : ContDiffAt ℝ ∞ θ x) (i : Fin 3) (w : Vec m) (us : List V) :
    jet us (fun y => dot (θ y i) w) x = dot (row θ x us i) w := by
  have eq : (fun y => dot (θ y i) w) = fun y => ∑ j,w j * θ y i j := by
    funext y; simp [dot,mul_comm]
  rw [eq,jlin w (fun j y => θ y i j) (theta_coord sm i)]
  simp [row,dot,mul_comm]

theorem pair_bound (sm : ContDiffAt ℝ ∞ θ x) (cost : rowsSmall θ x vs A)
    (len : vs.length ≤ 6) (an : 0 ≤ A) (i j : Fin 3) :
    |jet vs (fun y => dot (θ y i) (θ y j)) x| ≤ 64*A := by
  let a := fun r y => θ y i r
  let b := fun r y => θ y j r
  have d := theta_coord sm
  have equ : (fun y => dot (θ y i) (θ y j)) = fun y => ∑ r,(a r*b r) y := rfl
  rw [equ,jsum (fun r => a r*b r) (fun r => (d i r).mul (d j r))]
  exact (jdot (a:=a) (b:=b) (d i) (d j) (vs:=vs)
    (fun us ws l r => cross_dot (cost us l i) (cost ws r j))).trans
      (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
        len).trans_eq (by norm_num)) an)

end HD44.Six.Counts.SparseRank.Tilt.Jet.Score
