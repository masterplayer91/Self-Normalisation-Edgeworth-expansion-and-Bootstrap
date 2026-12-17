import HD44.XCTranslate
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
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


open TrialPoly (entryD basisVec covar)
variable {ι : Type} [Fintype ι] {f : (Slot p → ℝ) → ℝ}

theorem flip_moving (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (j : Fin p)
    (x : Slot p → ℝ) :
    movingFace P n q a j (-Osc.Cubic.Observed.delta P n + flipThird p x) =
      movingFace P n q a j (-Osc.Cubic.Observed.delta P n + x) := by
  have e : Osc.Cubic.Observed.scatter P n (-Osc.Cubic.Observed.delta P n + flipThird p x) = Osc.Cubic.Observed.scatter P n (-Osc.Cubic.Observed.delta P n + x) := by
    funext i l
    simp [Osc.Cubic.Observed.scatter,addCenter,flipThird,flipSign,isThird]
  have z (t : Jet.Tuple p 6) :
      coord33 P n (-Osc.Cubic.Observed.delta P n + flipThird p x) t = coord33 P n (-Osc.Cubic.Observed.delta P n + x) t := by
    simp [coord33,addCenter,flipThird,flipSign,isThird,←add_assoc]
  have z' (t : Jet.Tuple p 4) :
      coord4 P n (-Osc.Cubic.Observed.delta P n + flipThird p x) t = coord4 P n (-Osc.Cubic.Observed.delta P n + x) t := by
    simp [coord4,addCenter,flipThird,flipSign,isThird]
  simp only [movingFace,correctionAt,fourSheet,pairedSheet,e,z,z']

theorem single_zero (sm : ContDiffAt ℝ ∞ (movingFace P n q a j) (-Osc.Cubic.Observed.delta P n))
    {u : Fin k → Slot p} (sg : SingleThird u) :
    entryD (movingFace P n q a j) (-Osc.Cubic.Observed.delta P n) k u = 0 := by
  have h := at_translate sm (flipThird p) u
  simp only [flip_moving,flipThird_basis] at h
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun i => flipSign (u i))
    (fun i => basisVec (u i)),flipThird_prod u sg,neg_one_smul,
    entryD,iteratedFDeriv_comp_add_left,add_zero] at h
  exact eq_zero_of_neg_eq h.symm

theorem covInsert_scatter (fac : Factor P F) (n : ℕ) [NeZero n] (d : Arr p) :
    Osc.Cubic.Observed.scatter P n (-Osc.Cubic.Observed.delta P n + covInsert p d) = (n:ℝ) • cov n F d := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have mp := mu_pos (n:=n) (p:=p)
  funext i l
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,cov,←mu_sq,
    show gram (rowsOf F) i l = correl P i l from fac i l]
  simp only [Osc.Cubic.Observed.scatter,addCenter,covInsert,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply,Pi.add_apply,Pi.neg_apply,←add_assoc,add_neg_cancel,zero_add]
  field_simp
  ring

theorem covInsert_moving (fac : Factor P F) (n : ℕ) [NeZero n] (q a : ℝ)
    (j : Fin p) (d : Arr p) :
    movingFace P n q a j (-Osc.Cubic.Observed.delta P n + covInsert p d) = chart n F q a j d := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have z : correctionAt P n q a (-Osc.Cubic.Observed.delta P n + covInsert p d) = 0 := by
    simp [correctionAt,fourSheet,pairedSheet,coord4,coord33,addCenter,covInsert,
      truncateAt,tally,partialSum,layer]
  rw [movingFace,covInsert_scatter fac,z,sub_zero,level_scale n np,chart,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,sqrt_mul np.le,mul_div_cancel_left₀ _ (sqrt_pos.mpr np).ne']

theorem covInsert_entry (fac : Factor P F)
    (sm : ContDiffAt ℝ ∞ (movingFace P n q a j) (-Osc.Cubic.Observed.delta P n))
    (u : Fin k → Coord p) :
    entryD (movingFace P n q a j) (-Osc.Cubic.Observed.delta P n) k (fun i => covar (u i)) =
      entryD (chart n F q a j) 0 k u := by
  have h := at_translate sm (covInsert p) u
  simp only [covInsert_moving fac,covInsert_basis] at h
  exact h.symm

end HD44.Six.Counts.SparseRank.Pop
