import HD44.SeparateCosts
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

/-- Conditional reduction with no existential choice of correction,
local polynomial, envelope, coefficient table or signed cancellation. -/
theorem target_of_probes (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (localBounds : ProbeEstimates η M κ K b ρ) :
    HD44.Target η M κ K b ρ := by
  let T := locationCost η K
  let S := fun J => shifts M K T κ J 1
  unfold ProbeEstimates at localBounds
  dsimp only at localBounds
  obtain ⟨A,hA,big,cap,di⟩ := (localBounds.and_eventually
    ((eventually_ge_atTop (exp 4)).and
      ((eventually_ge_atTop (2 * millsPrice (wc M T 4) T)).and
        (eventually_ge_atTop (2*fittedBase M T κ))))).exists
  have ap : 1 ≤ A := by linarith [two_le big]
  have room : fittedBase M T κ ≤ A/2 := by linarith
  let C := reserveMass A K T
  obtain ⟨J,hJ,tj,jl⟩ := (hA.and_eventually
    ((Correction.tuning ep (le_refl (1:ℝ)) M K 1 1).and
      (eventually_ge_atTop (2*C+1)))).exists
  obtain ⟨L,hL,tl,wide,fl⟩ := (hJ.and_eventually
    (tj.and ((eventually_gt_atTop (HD44.Six.scale J 1 + 4 + (combined A K T + S J))).and
      (eventually_ge_atTop (fee M K T κ))))).exists
  obtain ⟨δ,hδ,t⟩ := (hL.and_eventually tl).exists
  obtain ⟨B,⟨τ,tp,localB⟩,large⟩ := (hδ.and_eventually (eventually_ge_atTop (exp 4))).exists
  obtain ⟨u,up,hu⟩ := Metric.mem_nhds_iff.mp (central_room ep B K T)
  let r := min (min (min τ u) (1/(1+M))) (min (window η M K T κ) (Mill.limit η M K))
  have rp : 0 < r := lt_min (lt_min (lt_min tp up) (by positivity))
    (lt_min (window_pos mn ep kp K T) (limit_pos η M K mn))
  refine ⟨max (allowance C J 1 M δ B K T 0) r⁻¹,
    (inv_pos.mpr rp).trans_le (le_max_right _ _),?_⟩
  intro n p nn pp P law
  by_cases hz : goalRate n p < r
  · obtain ⟨h1,h2⟩ := lt_min_iff.mp hz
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
    obtain ⟨ω,eq,dom,cost⟩ := invoice_exists ku law fac loc (two_le big)
    apply csSup_le
    · exact ⟨_,η,⟨le_rfl,by linarith⟩,rfl⟩
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨fit,pop⟩ := localB n p hτ hw P law a ha q loc lo pos F fac ω eq
    let data := makeRun t.constants mn kp ku law fac loc lo hw ha ap room dom cost jl fl fit
    have ob := population_both kp ku ep law fac loc pos (regime mn kp (lt_min_iff.mp hw).1)
      ha (two_le large) sm0 r0 pop
    exact (coverage_two_bases t.constants t.price mn kp ku law fac loc lo gauss hw sm eu cap tiny
      big large ha.1 wide data ob).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) goal_pos.le)
  · refine (small_sample P ep eu).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) goal_pos.le))
    rw [← div_eq_inv_mul]
    exact (one_le_div rp).mpr (le_of_not_gt hz)

end SparseRank
end Counts
end HD44.Six
