import HD44.XCSmooth
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}


variable {Q : CovArray p} {c : ℝ}
theorem gram_scale (c : ℝ) (D : Rows m p) (i j : Fin p) :
    gram (c • D) i j = c ^ 2 * gram D i j := by
  simp only [gram,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl (fun k _ => by ring)

theorem hits_scaled (cp : 0 < c) (D : Rows m p) (r : ℝ) :
    hits (c • D) r = hits D r := by
  have e (j : Fin p) (z : Vec m) : linCol (c • D) j z = linCol D j z := by
    rw [linCol,linCol,norm_gram,gram_scale,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq cp.le,←norm_gram]
    have h : (∑ i, z i * (c • D) i j) = c * ∑ i,z i*D i j := by
      simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl (fun k _ => by ring)
    rw [h,mul_div_mul_left _ _ cp.ne']
  funext I
  simp only [hits,e]

theorem realize_scale (cp : 0 < c) (h : ∃ D, submatch Q I D) :
    ∃ D, submatch (c • Q) I D := by
  obtain ⟨⟨m,D⟩,hd⟩ := h
  refine ⟨⟨m, √c • D⟩,fun i hi j hj => ?_⟩
  change gram (√c • D) i j = c * Q i j
  rw [gram_scale,Real.sq_sqrt cp.le,hd i hi j hj]

theorem minor_scale (cp : 0 < c) (Q : CovArray p) (I : Finset (Fin p)) (r : ℝ) :
    hits (localRows (c • Q) I).2 r I = hits (localRows Q I).2 r I := by
  by_cases u : ∃ D, submatch Q I D
  · have v := realize_scale cp u
    rw [localRows,localRows,dif_pos u,dif_pos v]
    have w : ∀ i ∈ I, ∀ j ∈ I,gram v.choose.2 i j = gram (√c • u.choose.2) i j := by
      intro i hi j hj
      rw [v.choose_spec i hi j hj,gram_scale,Real.sq_sqrt cp.le,u.choose_spec i hi j hj]
      rfl
    have d := congrFun (hits_gram (mask_rows w) r) I
    rwa [minor_hits,minor_hits,hits_scaled (Real.sqrt_pos.mpr cp)] at d
  · have v : ¬ ∃ D, submatch (c • Q) I D := by
      intro h
      have k := realize_scale (inv_pos.mpr cp) h
      rw [inv_smul_smul₀ cp.ne'] at k
      exact u k
    rw [localRows,localRows,dif_neg u,dif_neg v]

theorem level_scale (n : ℕ) (cp : 0 < c) (Q : CovArray p) (q a : ℝ) :
    levelAt n (c • Q) q a = levelAt n Q q a := by
  simp only [levelAt,Osc.Cubic.Observed.cdf,minor_scale cp]

end HD44.Six.Counts.SparseRank.Pop
