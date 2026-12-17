import HD44.SBumpInv
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Tilt.Jet
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y D : Rows n p}
variable {q c T U V r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {z : E} {vs : List E} {P : E → Prop}

namespace SBump



lemma Priced.add_term (hf : Priced P z q U f) (hg : Priced P z q V g) (gz : g z = 0) :
    Priced P z q (U+V) (f + g) := by
  refine ⟨add_nonneg hf.nn hg.nn,hf.smooth.add hg.smooth,?_,?_⟩
  · rw [Pi.add_apply,gz,add_zero]; exact hf.unit
  intro ws ne good len
  rw [Level.add hf.smooth hg.smooth,add_div]
  exact (abs_add_le _ _).trans (add_le_add (hf.coeff ws ne good len) (hg.coeff ws ne good len))

def bilinearPrice := (4:ℝ)^10 * (4*4)

/-- Each row derivative carries one inverse power of q and each row
vanishes at the base. Thus two rows carry an inverse square. -/
lemma bilinear (qp : 0 < q) (l r : E →L[ℝ] ℝ) (lz : l z = 0) (rz : r z = 0)
    (bd : ∀ a, P a → |l a| ≤ 4/q) (bd' : ∀ a, P a → |r a| ≤ 4/q) :
    Priced P z q bilinearPrice (⇑l * ⇑r) := by
  have sl := l.contDiff.contDiffAt (x:=z) (n:=∞)
  have sr := r.contDiff.contDiffAt (x:=z) (n:=∞)
  refine ⟨by unfold bilinearPrice; positivity,sl.mul sr,by simp [lz],?_⟩
  intro ws ne good len
  have nn : 0 ≤ 4/q := by positivity
  have a := Level.prod_residual sl sr nn nn ne good
    (fun _ h _ e => Level.linear l nn h e bd) (fun _ h _ e => Level.linear r nn h e bd')
  rw [rz,lz,mul_zero,zero_mul,sub_zero,sub_zero] at a
  refine a.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) len) (mul_nonneg nn nn)).trans_eq ?_)
  unfold bilinearPrice
  ring

def meanPrice (c U : ℝ) := 8 + 4^10 * (U/c^2 * 8)

lemma Priced.mean (hf : Priced P z q U f) (cp : 0 < c) (cq : c ≤ q)
    (l : E →L[ℝ] ℝ) (lz : l z = 0) (bd : ∀ a, P a → |l a| ≤ 8)
    (good : ∀ a ∈ vs, P a) (len : vs.length ≤ 10) :
    |jet vs (f * ⇑l) z| ≤ meanPrice c U := by
  have un := hf.nn
  have sn : 0 ≤ (8:ℝ) := by norm_num
  have nn : 0 ≤ U/q^2 := by positivity
  by_cases ne : vs = []
  · rw [ne,jet,Pi.mul_apply,lz,mul_zero,abs_zero]
    unfold meanPrice
    positivity
  have a := Level.prod_residual hf.smooth l.contDiff.contDiffAt nn sn ne good
    (fun xs h t e => hf.coeff xs h e (t.le.trans len))
    (fun xs h _ e => Level.linear l sn h e bd)
  rw [lz,mul_zero,sub_zero] at a
  have u : |f z * jet vs l z| ≤ 8 := by
    rw [abs_mul]
    exact (mul_le_mul hf.unit (Level.linear l sn ne good bd)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have b := a.trans (mul_le_mul
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) len)
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left un (by positivity)
        (pow_le_pow_left₀ cp.le cq 2)) sn) (mul_nonneg nn sn) (by positivity))
  unfold meanPrice
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp b).1,(abs_le.mp u).1],
    by linarith only [(abs_le.mp b).2,(abs_le.mp u).2]⟩

end SBump

end HD44.Six.Counts.SparseRank.TrialPoly
