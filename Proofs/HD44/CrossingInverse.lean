import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import HD44.RankDerivative
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators ContDiff Classical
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [FiniteDimensional ℝ E]

def Graph (f : E × ℝ → ℝ) (z : E × ℝ) := (z.1,f z)

theorem local_graph {f : E × ℝ → ℝ} {u : ℝ}
    (hf : ContDiffAt ℝ ∞ f (0,u)) (hn : fderiv ℝ f (0,u) (0,1) ≠ 0) :
    ∃ g : E × ℝ → E × ℝ, g (0,f (0,u)) = (0,u) ∧
      ContDiffAt ℝ ∞ g (0,f (0,u)) ∧
      (∀ᶠ y in 𝓝 (0,f (0,u)), Graph f (g y) = y) ∧
      (∀ᶠ x in 𝓝 (0,u), g (Graph f x) = x) := by
  let d := fderiv ℝ f (0,u)
  let A := (ContinuousLinearMap.fst ℝ E ℝ).prod d
  have ker : LinearMap.ker A.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x,r⟩ h
    change (x,d (x,r)) = (0,0) at h
    obtain ⟨rfl,hr⟩ := Prod.mk.inj h
    rw [show ((0:E),r) = r • ((0:E),(1:ℝ)) by simp, map_smul, smul_eq_mul] at hr
    rw [(mul_eq_zero.mp hr).resolve_right hn]
    rfl
  have sur := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp
    (LinearMap.ker_eq_bot.mp ker)
  let B := ContinuousLinearEquiv.ofBijective A ker (LinearMap.range_eq_top.mpr sur)
  have df : HasFDerivAt (Graph f) (B : (E × ℝ) →L[ℝ] E × ℝ) (0,u) :=
    hasFDerivAt_fst.prodMk (hf.differentiableAt (by simp)).hasFDerivAt
  have h : ContDiffAt ℝ ∞ (Graph f) (0,u) := contDiffAt_fst.prodMk hf
  have one : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have strict := h.hasStrictFDerivAt' df one
  exact ⟨h.localInverse df one,h.localInverse_apply_image df one,h.to_localInverse df one,
    strict.eventually_right_inverse,strict.eventually_left_inverse⟩

variable {u q α : ℝ} [NeZero p] [NeZero m]

lemma rational_cut (sy : safe D) (qu : q < u) (eq : cdfAt n D u = α)
    (strict : ∀ᶠ r in 𝓝 u, cdfAt n D r = α → r = u) :
    cut n D q α = u := by
  have mono := cdf_mono n sy
  have dense (s : ℝ) (hs : u < s) : ∃ r ∈ crosses n D q α, r < s := by
    obtain ⟨l,t,⟨hl,ht⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp strict
    obtain ⟨r,ur,rt⟩ := exists_rat_btwn (lt_min ht hs)
    have le : α ≤ cdfAt n D r := eq.ge.trans (mono ur.le)
    have ne : cdfAt n D r ≠ α :=
      fun h => ur.ne' (sub ⟨hl.trans ur,(lt_min_iff.mp rt).1⟩ h)
    exact ⟨r,⟨r,rfl,qu.trans ur,lt_of_le_of_ne le ne.symm⟩,(lt_min_iff.mp rt).2⟩
  obtain ⟨v,hv,_⟩ := dense (u+1) (by linarith)
  apply le_antisymm
  · exact le_of_forall_gt_imp_ge_of_dense fun t ht => by
      obtain ⟨r,hr,rt⟩ := dense t ht
      exact (csInf_le ⟨_,crosses_lower _ _ _ _⟩ hr).trans rt.le
  · apply le_csInf ⟨v,hv⟩
    rintro _ ⟨r,rfl,_,hr⟩
    exact le_of_not_gt fun h => (not_lt.mpr ((mono h.le).trans eq.le)) hr

end Tilt

end HD44.Six.Counts.SparseRank
