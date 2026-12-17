import HD44.ActualTilt
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Tilt
variable {m : ℕ}

open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair
variable {n p : ℕ} {D : Rows m p} {I J : Finset (Fin p)}
variable {l l₀ a b c x y : Vec p}

open Matrix
variable {Q : Mat p} {d : ℝ}

lemma principal (pd : Q.PosDef) (I : Finset (Fin p)) :
    (Q.submatrix (fun i : I => i.val) (fun i : I => i.val)).PosDef := by
  let B : Matrix (Fin p) I ℝ := fun i j => if i = j.val then 1 else 0
  have proj (x : I → ℝ) (i : I) : B.mulVec x i.val = x i := by
    simp [mulVec,dotProduct,B,ite_mul,Subtype.val_inj]
  have inj : Function.Injective B.mulVec := by
    intro x y h
    funext i
    rw [← proj x i, h, proj]
  have eq : B.conjTranspose * Q * B = Q.submatrix (fun i : I => i.val) (fun i : I => i.val) := by
    ext i j
    simp [Matrix.mul_apply,B,ite_mul,mul_ite,Matrix.conjTranspose_apply]
  rw [← eq]
  exact pd.conjTranspose_mul_mul_same inj

theorem minor_lift (pd : Q.PosDef)
    (h : ∀ i ∈ I, ∀ j ∈ I, Q i j = gram D i j / d) : Nonempty (Lift D I) := by
  obtain ⟨U,hu⟩ := (principal pd I).isUnit
  let A := (↑(U⁻¹) : Matrix I I ℝ)
  let z (x : Vec p) := A.mulVec (fun i => x i.val)
  have solution (x : Vec p) :
      (Q.submatrix (fun i : I => i.val) (fun i : I => i.val)).mulVec (z x) =
        (fun i : I => x i.val) := by
    unfold z A
    rw [mulVec_mulVec,← hu, Units.mul_inv,one_mulVec]
  let g (x : Vec p) (r : Fin m) := ∑ i : I, D r i * z x i / d
  refine ⟨⟨g,?_,?_,?_⟩⟩
  · funext r
    simp [g,z,mulVec,dotProduct]
  · rw [contDiff_pi]
    intro r
    unfold g z mulVec dotProduct
    exact ContDiff.sum fun i _ => (contDiff_const.mul (ContDiff.sum fun j _ =>
      contDiff_const.mul (contDiff_apply ℝ ℝ j.val))).div_const d
  · intro x j hj
    have e := congrFun (solution x) ⟨j,hj⟩
    refine Eq.trans ?_ e
    simp only [col,g,mulVec,dotProduct,submatrix_apply,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [h j hj i i.property, gram, sum_div, sum_mul]
    apply sum_congr rfl
    intro r _
    ring

def Regular (n : ℕ) (D : Rows m p) : Prop :=
  ∀ I : Finset (Fin p), I.card ≤ order n p → Nonempty (Lift D I)

variable [NeZero p] [NeZero n] {M κ K β ρ : ℝ} {P : RowLaw p} {F : Mat p} {Y : Rows n p}

lemma pop_regular (kp : 0 < κ) (law : Laws P M κ K β ρ) (fac : Factor P F) :
    Regular n (rowsOf F) := by
  have sy : (corrMat P).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,corrMat]
    exact corr_symm P _ _
  intro I _
  apply minor_lift (d := 1) (full_pd kp sy (pop_elliptic law.spec))
  intro i _ j _
  rw [div_one]
  exact (fac i j).symm

lemma fit_regular (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K β ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 Y) : Regular n Y := by
  intro I hi
  rcases I.eq_empty_or_nonempty with h|ne
  · exact ⟨⟨fun _ => 0,rfl,contDiff_const,by simp [h]⟩⟩
  have chart := scatter_chart mn r cl hi
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have el := block_elliptic kp law.spec chart.sym dp chart.near r.patchable ne
  apply minor_lift (d := n) (full_pd (by linarith : 0 < κ/2) chart.sym el)
  intro i he j hj
  simp [patch,he,hj,scatter]

end Tilt

end HD44.Six.Counts.SparseRank
