import HD44.XCPathBounds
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

theorem sum_disp (g d : ι → ℝ → ℝ) (hn : 0 ≤ A) (wn : 0 ≤ L)
    (dg : ∀ t ∈ unitSeg, ∀ i, HasDerivAt (g i) (d i t) t)
    (bd : ∀ t ∈ unitSeg, L * ∑ i, |d i t| ≤ A) (ht : t ∈ unitSeg) :
    L * ∑ i, |g i t - g i 0| ≤ A := by
  let σ := fun i => if 0 ≤ g i t - g i 0 then (1:ℝ) else -1
  let G := fun r => L * ∑ i, σ i * g i r
  let D := fun r => L * ∑ i, σ i * d i r
  have eq : G t - G 0 = L * ∑ i, |g i t - g i 0| := by
    unfold G
    rw [←mul_sub,←sum_sub_distrib]
    congr 1
    apply sum_congr rfl; intro i _
    rw [←mul_sub]
    unfold σ
    split
    · rw [one_mul,abs_of_nonneg (by assumption)]
    · rw [neg_one_mul,abs_of_neg (lt_of_not_ge (by assumption))]
  have hd (r : ℝ) (hr : r ∈ unitSeg) : HasDerivWithinAt G (D r) unitSeg r := by
    apply HasDerivAt.hasDerivWithinAt
    exact (HasDerivAt.sum (u:=univ) fun i _ => (dg r hr i).const_mul (σ i)).const_mul L
  have v (r : ℝ) (hr : r ∈ unitSeg) : ‖D r‖ ≤ A := by
    rw [Real.norm_eq_abs, show D r = _ from rfl,abs_mul,abs_of_nonneg wn]
    refine le_trans ?_ (bd r hr)
    apply mul_le_mul_of_nonneg_left _ wn
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum; intro i _
    simp only [abs_mul,σ]
    split <;> simp
  have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd v (convex_Icc _ _)
    (show 0 ∈ unitSeg from ⟨le_rfl,zero_le_one⟩) ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1,eq] at m
  exact (le_abs_self _).trans (m.trans (mul_le_of_le_one_right hn ht.2))

def flow (f : (Slot p → ℝ) → ℝ) (x : Slot p → ℝ) (k : ℕ) (u : Fin k → Slot p) (t : ℝ) :=
  ∑ j, x j * entryD f (path x t) (k+1) (Fin.cons j u)

theorem flow_deriv (u : Fin k → Slot p) (sm : ContDiffAt ℝ ∞ f (path x t)) :
    HasDerivAt (fun s => entryD f (path x s) k u) (flow f x k u t) t := by
  let D := iteratedFDeriv ℝ k f
  let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Slot p → ℝ) ℝ
    (fun i => basisVec (u i))
  have h : DifferentiableAt ℝ D (path x t) :=
    (sm.iteratedFDeriv_right (i:=k) (m:=1) (by rw [←Nat.cast_one,←Nat.cast_add];exact_mod_cast (show ((1+k:ℕ):ℕ∞) ≤ ⊤ from le_top))).differentiableAt le_rfl
  have dt : HasDerivAt (path x) x t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const x).const_add (-x)
  have d := E.hasFDerivAt.comp_hasDerivAt t (h.hasFDerivAt.comp_hasDerivAt t dt)
  have eq : x = ∑ j, x j • basisVec j := by
    funext i
    simp [Finset.sum_apply,basisVec,mul_ite]
  have e : E (fderiv ℝ D (path x t) x) = flow f x k u t := by
    conv_lhs => arg 2; arg 2; rw [eq]
    simp only [map_sum,map_smul,smul_eq_mul,flow]
    apply sum_congr rfl; intro i _
    rw [entryD,iteratedFDeriv_succ_apply_left]
    simp only [Fin.cons_zero,E,D,ContinuousMultilinearMap.apply_apply]
    apply congrArg (fun a => x i * a)
    apply congrArg _
    funext l
    simp [Fin.tail]
  rw [←e]
  exact d

theorem complete_words (g : (Fin (k+1) → Slot p) → ℝ) :
    (∑ u : Fin k → Slot p,∑ j,g (Fin.cons j u)) = ∑ w,g w := by
  let e := Fin.consEquiv (n:=k) (fun _ => Slot p)
  rw [sum_comm,←e.sum_comp,Fintype.sum_prod_type]
  rfl

end HD44.Six.Counts.SparseRank.Pop
