import HD44.FaceCoverage
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false

set_option linter.unusedSectionVars false

def FaceTests (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∃ H : ℝ, ∃ᶠ A in atTop, ∃ᶠ J in atTop, ∃ᶠ Z in atTop, ∃ᶠ L in atTop,
    ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ B in atTop, ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
        ∀ ω : Weights p (reserveMass A K T), ω.w = invoice F q A →
          Fits P n F ω q a M K T κ A H J L δ ∧
          Nonempty (PopulationFaces P n F ω q a M T κ η δ B Z L)

theorem one_location (ep : 0 < η) (K : ℝ) : 1 ≤ locationCost η K := by
  have a := dens0_pos
  have b : 0 < intensity η K := zero_lt_one.trans_le intensity_one
  have c := level_pos ep
  unfold locationCost
  exact le_add_of_le_of_nonneg (by norm_num) (by positivity)

/-- Reduction using polynomial intersections, with no relative approximation
required for intersections of exact random thresholds. -/
theorem target_of_faces (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (localBounds : FaceTests η M κ K b ρ) : HD44.Target η M κ K b ρ := by
  let T := locationCost η K
  have tp1 := one_location ep K
  obtain ⟨H,h⟩ := localBounds
  obtain ⟨A,hA,ap⟩ := (h.and_eventually (eventually_ge_atTop 2)).exists
  let C := reserveMass A K T
  obtain ⟨J,hJ,tj⟩ := (hA.and_eventually (Correction.tuning ep (le_refl (1:ℝ)) M K 1 1)).exists
  obtain ⟨Z,hZ,zp⟩ := (hJ.and_eventually (eventually_ge_atTop (1+4*M))).exists
  obtain ⟨L,hL,tl,wide,fl,cl⟩ := (hZ.and_eventually
    (tj.and ((eventually_gt_atTop (requiredWidth M K T κ A H J)).and
      ((eventually_ge_atTop (fee M K T κ)).and
        (eventually_ge_atTop (Osc.Cubic.cost M Z T b ρ)))))).exists
  obtain ⟨δ,hδ,t⟩ := (hL.and_eventually tl).exists
  obtain ⟨B,⟨τ,tp,localB⟩,bt⟩ := (hδ.and_eventually (eventually_ge_atTop 2)).exists
  obtain ⟨u,up,hu⟩ := Metric.mem_nhds_iff.mp (central_room ep B K T)
  let r := min (min (min (min τ u) (1/(1+M))) (Osc.Cubic.radius M Z T b ρ))
    (min (window η M K T κ) (Mill.limit η M K))
  have rp : 0 < r := lt_min (lt_min (lt_min (lt_min tp up) (by positivity)) (Osc.Cubic.radius_pos mn tp1 bp ru Z))
    (lt_min (window_pos mn ep kp K T) (limit_pos η M K mn))
  refine ⟨max (faceAllowance C J M δ B K T L) r⁻¹,
    (inv_pos.mpr rp).trans_le (le_max_right _ _),?_⟩
  intro n p nn pp P law
  by_cases hz : goalRate n p < r
  · obtain ⟨h1',h2⟩ := lt_min_iff.mp hz
    obtain ⟨h1,hc⟩ := lt_min_iff.mp h1'
    obtain ⟨h0,hM⟩ := lt_min_iff.mp h1
    obtain ⟨hτ,hU⟩ := lt_min_iff.mp h0
    have mem : goalRate n p ∈ Metric.ball (0:ℝ) u := by
      rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos goal_pos]
    obtain ⟨sm0,r0,tiny⟩ := hu mem
    obtain ⟨hw,hl⟩ := lt_min_iff.mp h2
    have e := (lt_div_iff₀ (by positivity : 0 < 1+M)).mp hM
    have sm : M*goalRate n p ≤ 1 := by nlinarith [goal_pos (n:=n) (p:=p)]
    obtain ⟨q,loc,gauss,lo,pos⟩ := choose_location mn ep kp.le ku law.std law.spec hl
    obtain ⟨F,fac⟩ := factor_exists kp.le law.spec
    obtain ⟨ω,eq,dom,cost⟩ := invoice_exists ku law fac loc ap
    apply csSup_le
    · exact ⟨_,η,⟨le_rfl,by linarith⟩,rfl⟩
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨fit,⟨pop⟩⟩ := localB n p hτ hw P law a ha q loc lo pos F fac ω eq
    exact (face_coverage mn kp ku bp ru law fac loc lo gauss pos hw hl hc sm sm0 t ha
      ap bt zp fl wide cl dom cost fit pop).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) goal_pos.le)
  · refine (small_sample P ep eu).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) goal_pos.le))
    rw [← div_eq_inv_mul]
    exact (one_le_div rp).mpr (le_of_not_gt hz)

end SparseRank
end Counts
end HD44.Six
