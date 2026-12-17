import Wild45.Sandwich
import Wild45.Numerator
import Wild45.Scatter
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


open Set
def obs (R : Rule) (z : ℝ) :=
  match R with
  | .single T _ | .doubleFit T _ => coordScore T z
  | .twoRun .. => G |z|

theorem normal_strict : StrictMono Φ := strictMono_of_deriv_pos fun z => by
  rw [(cdf_derivative z).deriv]
  exact pos_pdf z

theorem G_strict : StrictMonoOn G (Ici 0) := by
  intro x hx y hy h
  rw [absolute_level hx, absolute_level hy]
  linarith [normal_strict h]

theorem obs_cont (R : Rule) : Continuous (obs R) := by
  have c : Continuous Φ := continuous_iff_continuousAt.mpr fun t => (cdf_derivative t).continuousAt
  cases R with
  | single T ν | doubleFit T ν =>
    cases T with
    | upper => exact continuous_id
    | absolute => exact continuous_abs
  | twoRun ν₁ ν₂ =>
    have e : obs (.twoRun ν₁ ν₂) = fun z => 2 * Φ |z| - 1 := by
      funext z
      exact absolute_level (abs_nonneg z)
    rw [e]
    exact (continuous_const.mul (c.comp continuous_abs)).sub continuous_const

theorem same_obs (R : Rule) {z w : ℝ} (e : obs R z = obs R w) : |z| = |w| := by
  cases R with
  | single T ν | doubleFit T ν =>
    cases T with
    | upper => exact congrArg abs (show z = w from e)
    | absolute => exact e
  | twoRun ν₁ ν₂ => exact G_strict.injOn (abs_nonneg z) (abs_nonneg w) e

def trajectory (R : Rule) (u z v : ℝ) := obs R ((z+u)/√v)
def atVar (R : Rule) (u z : ℝ) := trajectory R u z (1+u^2)

theorem traj_cont (R : Rule) (u z : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => trajectory R u p.1 p.2) (z,1+u^2) := by
  exact (obs_cont R).continuousAt.comp
    ((continuousAt_fst.add continuousAt_const).div continuousAt_snd.sqrt
      (show √(1+u^2) ≠ 0 by positivity))

theorem atVar_cont (R : Rule) (u : ℝ) : Continuous (atVar R u) :=
  (obs_cont R).comp ((continuous_id.add continuous_const).div_const _)

theorem atomless (R : Rule) (u t : ℝ) : ∀ᵐ z ∂N01, atVar R u z ≠ t := by
  by_cases ex : ∃ y, atVar R u y = t
  · obtain ⟨y,hy⟩ := ex
    have single (z : ℝ) : N01 {z} = 0 :=
      gaussianReal_absolutelyContinuous 0 (by norm_num : (1:ℝ≥0) ≠ 0) (measure_singleton z)
    rw [ae_iff]
    apply measure_mono_null (t:={y} ∪ {-2*u-y}) _
      (measure_union_null (single _) (single _))
    intro z hz
    have e : atVar R u z = t := not_not.mp hz
    have w := same_obs R (z:=(z+u)/√(1+u^2)) (w:=(y+u)/√(1+u^2)) (e.trans hy.symm)
    rw [abs_div,abs_div] at w
    have h := (div_left_inj' (by positivity : |√(1+u^2)| ≠ 0)).mp w
    simp only [Set.mem_union, Set.mem_singleton_iff]
    rcases abs_eq_abs.mp h with h|h
    · left; linarith
    · right; linarith
  · exact ae_of_all _ (not_exists.mp ex)

theorem shift_law (T : Target) (u t : ℝ) :
    N01.real {z | coordScore T ((z+u)/√(1+u^2)) ≤ t} = shiftCDF T u t := by
  have sp : 0 < √(1+u^2) := by positivity
  have eq : {z | coordScore T ((z+u)/√(1+u^2)) ≤ t} =
      {z | coordScore T (z+u) ≤ t*√(1+u^2)} := by
    ext z
    cases T <;> simp [coordScore,abs_div,abs_of_pos sp,div_le_iff₀ sp]
  rw [eq]
  cases T with
  | upper => exact transformCDF .upper u _ (by simp)
  | absolute =>
    by_cases ht : 0 ≤ t
    · rw [shiftCDF,if_pos ht]
      exact transformCDF .absolute u _ (by intro; positivity)
    · rw [shiftCDF,if_neg ht]
      have e : {z | coordScore Target.absolute (z+u) ≤ t*√(1+u^2)} = ∅ := by
        ext z
        exact iff_false_intro (not_le.mpr ((mul_neg_of_neg_of_pos (lt_of_not_ge ht) sp).trans_le
          (abs_nonneg _)))
      rw [e];simp

theorem rank_for_level (l : 0 < b) (v : b < 1) :
    ∃ s : ℝ, 0 < s ∧ G s = b ∧ sInf {t | b ≤ G t} = s := by
  obtain ⟨s,sp,se⟩ := attain (a:=(1+b)/2) (by linarith) (by linarith)
  have e : G s = b := by rw [absolute_level sp.le]; linarith
  refine ⟨s,sp,e,IsLeast.csInf_eq ⟨e.ge,?_⟩⟩
  intro t ht
  by_contra! ts
  have kt : G t < G s := by
    by_cases tp : 0 ≤ t
    · exact G_strict tp sp.le ts
    · exact (G_mono (le_of_not_ge tp)).trans_lt (G_strict (le_refl (0:ℝ)) sp.le sp)
  exact not_le.mpr kt (e.trans_le ht)

theorem reference_eq (R : Rule) (u t : ℝ) :
    reference R u t = N01.real {z | atVar R u z ≤ t} := by
  cases R with
  | single T ν | doubleFit T ν => exact (shift_law T u t).symm
  | twoRun ν₁ ν₂ =>
    rw [reference,scoreCDF]
    split_ifs with l v
    · have h := atomless (.twoRun ν₁ ν₂) u 0
      rw [ae_iff] at h
      symm
      unfold Measure.real
      rw [measure_mono_null _ h,ENNReal.toReal_zero]
      intro z hz
      have hn : 0 ≤ atVar (.twoRun ν₁ ν₂) u z := measureReal_nonneg
      exact not_not.mpr (le_antisymm (le_trans hz l) hn)
    · have e : {z | atVar (.twoRun ν₁ ν₂) u z ≤ t} = Set.univ :=
        Set.eq_univ_of_forall fun z => le_trans measureReal_le_one v
      rw [e];simp
    · obtain ⟨s,sp,es,is⟩ := rank_for_level (lt_of_not_ge l) (lt_of_not_ge v)
      rw [is,←shift_law]
      congr 1
      ext z
      change |(z+u)/√(1+u^2)| ≤ s ↔ G |(z+u)/√(1+u^2)| ≤ t
      rw [←es]
      exact (G_strict.le_iff_le (abs_nonneg ((z+u)/√(1+u^2))) sp.le).symm

theorem score_identity (R : Rule) (z : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    score R (spike (amplitude u n) i z) = trajectory R u (numer z) (scatter z i u) := by
  cases R with
  | single T ν | doubleFit T ν => exact scalar_score T z i u
  | twoRun ν₁ ν₂ => exact congrArg G (scalar_score .absolute z i u)

end Wild45
#print axioms Wild45.reference_eq
#print axioms Wild45.atomless
#print axioms Wild45.score_identity
