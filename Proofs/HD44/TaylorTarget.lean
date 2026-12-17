import HD44.PopulationIntegral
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

def UniformTaylorIntegrals (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∃ S : ℝ, 0 ≤ S ∧ ∃ᶠ A in atTop, ∃ᶠ J in atTop, ∃ᶠ Z in atTop, ∃ H : ℝ, ∃ᶠ L in atTop,
    ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ B in atTop, ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
        ∀ ω : Weights p (reserveMass A K T), ω.w = invoice F q A →
          DesignIntegrals P n F ω q a M K T κ A S J L δ ∧
          Nonempty (PopulationIntegral P n F ω q a M T κ δ B Z H)

theorem endpoint_room (v : ℝ) :
    ∀ᶠ x : ℝ in 𝓝 (0:ℝ), v*x ≤ 1/4 := by
  have c : ContinuousAt (fun x => v*x) 0 := by fun_prop
  filter_upwards [c.eventually (gt_mem_nhds (b:=(1:ℝ)/4) (by norm_num))] with x h
  exact le_of_lt h

/-- Only local Gaussian coefficient, fourth directional derivative and
polynomial block integral estimates remain as inputs. -/
theorem target_of_taylor_integrals (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (localBounds : UniformTaylorIntegrals η M κ K b ρ) : HD44.Target η M κ K b ρ := by
  let T := locationCost η K
  have tp1 := one_location ep K
  obtain ⟨S,sn,h⟩ := localBounds
  obtain ⟨A,hA,ap,base⟩ := (h.and_eventually ((eventually_ge_atTop 2).and
    (eventually_ge_atTop (2*fittedBase M T κ)))).exists
  have base' : fittedBase M T κ ≤ A/2 := by linarith
  let C := reserveMass A K T
  obtain ⟨J,hJ,tj,jl⟩ := (hA.and_eventually ((Correction.tuning ep (le_refl (1:ℝ)) M K 1 1).and
    (eventually_ge_atTop (2*C+1)))).exists
  obtain ⟨Z,⟨H,hZ⟩,zp⟩ := (hJ.and_eventually (eventually_ge_atTop (1+4*M))).exists
  obtain ⟨L,⟨hL,lc⟩,tl,wide,fl,cl⟩ := ((hZ.and_eventually (eventually_ge_atTop
    (2*observedCostAt η K M κ H))).and_eventually
    (tj.and ((eventually_gt_atTop (requiredWidth M K T κ A (trialCost S M) J)).and
      ((eventually_ge_atTop (fee M K T κ)).and
        (eventually_ge_atTop (Osc.Cubic.cost M Z T b ρ)))))).exists
  obtain ⟨δ,hδ,t⟩ := (hL.and_eventually tl).exists
  have large : observedCostAt η K M κ H ≤ L^2/2 := by nlinarith only [lc,t.lp]
  obtain ⟨B,⟨τ₀,tp₀,localB⟩,bt⟩ := (hδ.and_eventually (eventually_ge_atTop 2)).exists
  obtain ⟨v,vp,hv⟩ := Metric.mem_nhds_iff.mp
    (endpoint_room (2*Winner.inverseCost η T * fee M K T κ + H))
  let τ := min (min τ₀ v) (min (remainderLimit M S) (remainderLimit M H))
  have tp : 0 < τ := lt_min (lt_min tp₀ vp) (by unfold remainderLimit; positivity)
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
    obtain ⟨hv0,hs'⟩ := lt_min_iff.mp hτ
    obtain ⟨hτ₀,hv'⟩ := lt_min_iff.mp hv0
    obtain ⟨hs,hh⟩ := lt_min_iff.mp hs'
    have vs := hv (show goalRate n p ∈ Metric.ball (0:ℝ) v by
      rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos goal_pos])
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
    obtain ⟨fit0,⟨pop0⟩⟩ := localB n p hτ₀ hw P law a ha q loc lo pos F fac ω eq
    have fit := fit_of_integrals mn kp ku law fac loc lo hw hl t.constants ha
      (show 1 ≤ A by linarith) base' sn hs cost jl fl fit0
    obtain ⟨pop⟩ := observed_of_integral mn kp ku law fac loc lo pos hw hl t.constants ha
      bt sm0 r0 hh vs large fit pop0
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
