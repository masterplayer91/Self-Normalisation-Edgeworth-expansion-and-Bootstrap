import HD44.RLevelProduct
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
variable {m n p k : ℕ} {D : Rows m p} {j : Fin p}
variable {c q s u C N : ℝ} {L : Fin k → Fin p → Params p}

namespace Level
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {z : E} {vs : List E} {P : E → Prop} {U V : ℝ}

theorem const (ne : vs ≠ []) (b : ℝ) : jet vs (fun _ : E => b) z = 0 := by
  induction vs generalizing b with
  | nil => contradiction
  | cons v vs ih =>
    have e : along v (fun _ : E => b) = fun _ => 0 := by
      funext x
      simp [along]
    rw [jet,e]
    by_cases a : vs = []
    · rw [a,jet]
    · exact ih a 0

theorem linear (l : E →L[ℝ] ℝ) (un : 0 ≤ U)
    (ne : vs ≠ []) (good : ∀ a ∈ vs, P a) (bd : ∀ a,P a → |l a| ≤ U) :
    |jet vs l z| ≤ U := by
  cases vs with
  | nil => contradiction
  | cons v vs =>
    have e : along v l = fun _ => l v := by
      funext x
      simp [along,l.hasFDerivAt.fderiv]
    rw [jet,e]
    by_cases t : vs = []
    · rw [t,jet]
      exact bd v (good v List.mem_cons_self)
    · rw [const t,abs_zero]
      exact un

theorem square (l : E →L[ℝ] ℝ) (lz : l z = 0) (un : 0 ≤ U)
    (ne : vs ≠ []) (good : ∀ a ∈ vs, P a) (bd : ∀ a,P a → |l a| ≤ U)
    (len : vs.length ≤ 6) :
    |jet vs ((⇑l)*(⇑l)) z| ≤ 4^6 * (U*U) := by
  have h : ∀ ws : List E, ws ≠ [] → ws.length < vs.length → (∀ a ∈ ws,P a) →
      |jet ws l z| ≤ U := fun _ ne _ v => linear l un ne v bd
  have t := prod_residual l.contDiff.contDiffAt l.contDiff.contDiffAt un un ne good h h
  rw [lz,mul_zero,zero_mul,sub_zero,sub_zero] at t
  exact t.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) len) (by positivity))

def rad (l r : E →L[ℝ] ℝ) := fun x => √(1+l x*l x+r x*r x)

theorem radius (l r : E →L[ℝ] ℝ) (z : E) :
    ContDiffAt ℝ ∞ (rad l r) z ∧
    rad l r * rad l r = ((fun _ : E => (1:ℝ)) + (⇑l)*(⇑l)) + (⇑r)*(⇑r) := by
  have hp : ∀ x, (0:ℝ) < 1+l x*l x+r x*r x := fun x =>
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg _))
      (mul_self_nonneg _)
  constructor
  · exact (((contDiffAt_const.add (l.contDiff.contDiffAt.mul l.contDiff.contDiffAt)).add
      (r.contDiff.contDiffAt.mul r.contDiff.contDiffAt))).sqrt (hp z).ne'
  · funext x
    simp only [Pi.mul_apply,Pi.add_apply,rad,Real.mul_self_sqrt (hp x).le]

theorem radius_sq (l r : E →L[ℝ] ℝ) (lz : l z = 0) (rz : r z = 0) (un : 0 ≤ U)
    (ne : vs ≠ []) (good : ∀ a ∈ vs, P a)
    (bd : ∀ a,P a → |l a| ≤ U ∧ |r a| ≤ U)
    (len : vs.length ≤ 6) :
    |jet vs (rad l r * rad l r) z| ≤ 2 * 4^6 * (U*U) := by
  have a := l.contDiff.contDiffAt (x:=z) (n:=∞)
  have b := r.contDiff.contDiffAt (x:=z) (n:=∞)
  rw [(radius l r z).2,add (f := (fun _ : E => (1:ℝ)) + ⇑l*⇑l) (g := ⇑r*⇑r)
      (contDiffAt_const.add (a.mul a)) (b.mul b),
    add (g := ⇑l*⇑l) contDiffAt_const (a.mul a),const ne,zero_add]
  exact (abs_add_le _ _).trans ((add_le_add (square l lz un ne good (fun i h => (bd i h).1) len)
    (square r rz un ne good (fun i h => (bd i h).2) len)).trans_eq (by ring))

end Level

end HD44.Six.Counts.SparseRank.Tilt.Jet
