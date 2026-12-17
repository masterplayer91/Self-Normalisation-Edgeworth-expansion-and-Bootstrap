import HD44.TrialPolyCenter
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

open scoped ContDiff
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] {u r : ℝ} {x : X} {F : X × ℝ → ℝ}

def firstCross (F : X × ℝ → ℝ) (x : X) (q t : ℝ) :=
  sInf {s : ℝ | ∃ r : ℚ, s = r ∧ q < (r:ℝ) ∧ t < F (x,r)}

theorem local_root {l h : ℝ}
    (qu : q < u) (hu : u ∈ Set.Ioo l h)
    (eq : F (x,u) = t) (mono : StrictMonoOn (fun s => F (x,s)) (Set.Ioo l h))
    (low : ∀ s ∈ Set.Icc q l,F (x,s) < t) : firstCross F x q t = u := by
  let S := {s : ℝ | ∃ r : ℚ, s = r ∧ q < (r:ℝ) ∧ t < F (x,r)}
  have lb : u ∈ lowerBounds S := by
    rintro _ ⟨r,rfl,qr,cr⟩
    by_contra! hr
    rcases le_or_gt (r:ℝ) l with hrl|hrl
    · exact (not_le_of_gt (low _ ⟨qr.le,hrl⟩)) cr.le
    · have a : F (x,r) < F (x,u) := mono ⟨hrl,hr.trans hu.2⟩ hu hr
      exact not_le_of_gt cr (a.le.trans_eq eq)
  have dense (s : ℝ) (us : u < s) : ∃ r ∈ S, r < s := by
    obtain ⟨r,ur,rv⟩ := exists_rat_btwn (lt_min hu.2 us)
    have m : F (x,u) < F (x,r) := mono hu ⟨hu.1.trans ur,(lt_min_iff.mp rv).1⟩ ur
    exact ⟨r,⟨r,rfl,qu.trans ur,eq.symm.trans_lt m⟩,(lt_min_iff.mp rv).2⟩
  obtain ⟨r,hr,_⟩ := dense (u+1) (by linarith)
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense ?_) (le_csInf ⟨r,hr⟩ lb)
  intro s hs
  obtain ⟨a,ha,as'⟩ := dense s hs
  exact (csInf_le ⟨u,lb⟩ ha).trans as'.le

theorem tube_low (low : ∀ s ∈ Set.Icc q r,F (x,s) < t)
    (hc : ∀ s ∈ Set.Icc q r,ContinuousAt F (x,s)) :
    ∀ᶠ y in 𝓝 x,∀ s ∈ Set.Icc q r,F (y,s) < t := by
  have sub : {x} ×ˢ (Set.Icc q r) ⊆ interior (F ⁻¹' Set.Iio t) := by
    rw [Set.prod_subset_iff]
    rintro y (rfl : y = x) s hs
    exact mem_interior_iff_mem_nhds.mpr ((hc s hs).preimage_mem_nhds (gt_mem_nhds (low s hs)))
  obtain ⟨a,b,op,_,xa,ib,ab⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior sub
  filter_upwards [op.mem_nhds (xa (Set.mem_singleton x))] with y hy
  intro s hs
  change (y,s) ∈ F ⁻¹' Set.Iio t
  exact interior_subset (ab (show (y,s) ∈ a ×ˢ b from ⟨hy,ib hs⟩))

theorem mono_near (hf : ContDiffAt ℝ ∞ F (x,u))
    (hp : 0 < fderiv ℝ F (x,u) (0,1)) :
    ∃ l h, u ∈ Set.Ioo l h ∧
      ∀ᶠ y in 𝓝 x, StrictMonoOn (fun s => F (y,s)) (Set.Ioo l h) := by
  have c : ContinuousAt (fun z => fderiv ℝ F z (0,1)) (x,u) :=
    ((hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).continuousAt
  have w : ∀ᶠ z in 𝓝 (x,u), ContDiffAt ℝ 1 F z ∧ 0 < fderiv ℝ F z (0,1) :=
    ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).and
      (c.eventually (lt_mem_nhds hp))
  obtain ⟨a,xa,b,ub,sub⟩ := mem_nhds_prod_iff.mp w
  obtain ⟨l,h,lh,i⟩ := mem_nhds_iff_exists_Ioo_subset.mp ub
  refine ⟨l,h,lh,?_⟩
  filter_upwards [xa] with y hy
  have hh (v) (hv : v ∈ Set.Ioo l h) :
      HasDerivAt (fun s => F (y,s)) (fderiv ℝ F (y,v) (0,1)) v ∧
      0 < fderiv ℝ F (y,v) (0,1) := by
    obtain ⟨sm,pos⟩ := sub (show (y,v) ∈ a ×ˢ b from ⟨hy,i hv⟩)
    have line : HasDerivAt (fun s : ℝ => (y,s)) (0,1) v :=
      (hasDerivAt_const v y).prodMk (hasDerivAt_id' v)
    exact ⟨(sm.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt v line,pos⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun v hv => (hh v hv).1.continuousAt.continuousWithinAt) ?_
  intro v hv
  obtain ⟨d,hp'⟩ := hh v (interior_subset hv)
  rw [d.deriv]
  exact hp'

end HD44.Six.Counts.SparseRank.TrialPoly
