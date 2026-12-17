import HD44.ActiveBlocks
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

open Winner (Gate central inverse)

def rowsOf (F : Mat p) : Rows p p := fun i j => F j i

omit [NeZero p] in
theorem unit_population (std : standardRows P) (fac : Factor P F) (j : Fin p) :
    columnNorm (rowsOf F) j = 1 := by
  unfold columnNorm rowsOf
  simp_rw [sq,fac j j,(std j).2,Real.sqrt_one]

omit [NeZero p] in
theorem population_safe (std : standardRows P) (fac : Factor P F) : safe (rowsOf F) :=
  fun j => by rw [unit_population std fac];norm_num

omit [NeZero p] in
theorem population_hits (std : standardRows P) (fac : Factor P F) (u : ℝ) :
    hits (rowsOf F) u = joint (table F u) := by
  funext J
  rw [joint_eq]
  have h (x : Vec p) (j : Fin p) :
      linCol (rowsOf F) j x = correlatedObservation F x j := by
    rw [linCol,unit_population std fac,div_one]
    exact sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [hits,h]
  rfl

omit [NeZero n] in
theorem population_gate (kp : 0 < κ) (ku : 0 < K) (ep : 0 < η)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (pos : located p q η δ K) : Gate (rowsOf F) q η T := by
  let y := rowsOf F
  have hy : safe y := population_safe law.std fac
  refine ⟨hy,ep,loc.sp,zero_lt_one.trans_le loc.Ap,?_,loc.price⟩
  change cubeRank y q ≤ η/8
  unfold cubeRank
  rw [if_neg (not_exists.mpr hy)]
  let S := {z|∀ j, |linCol y j z| ≤ q}
  change (stdPi (Fin p)).real S ≤ η/8
  have mm (j) : Measurable (linCol y j) := by unfold linCol;fun_prop
  rcases pos with l|⟨sl,dp,du,mp,gap,cost⟩
  · let j : Fin p := 0
    refine (measureReal_mono (μ:=stdPi (Fin p)) (show S ⊆ slice y j (Set.Icc (-q) q)
      from fun z hz => abs_le.mp (hz j))).trans ?_
    exact (slice_mass hy j measurableSet_Icc).le.trans l
  have ms : MeasurableSet S := by
    unfold S
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (mm j).abs measurable_const
  have eq (i j : Fin p) : rij y i j = correl P i j := by
    simp only [rij,prj,y,unit_population law.std fac,div_one];exact fac i j
  have z := sum_pairs hy law.spec law.std kp.le ku ep.le sl dp du gap cost (by
    intro j k; rw [eq];linarith only [dp,mul_nonneg (abs_nonneg (correl P j k)) (sq_nonneg q)])
  refine empty_bound (fun j => measurableSet_Ioc.preimage (mm j)) ms ?_
    (fun j => slice_mass hy j (A:=band q) measurableSet_Ioc) z
    (mul_pos (by exact_mod_cast NeZero.pos p) mp)
  intro v hv j bad
  exact (not_lt.mpr ((le_abs_self (linCol y j v)).trans (hv j))) bad.1

theorem population_error (ku : 0 < K) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (r : Regime n p M κ) (qu : q ≤ u) :
    |cubeRank (rowsOf F) u - partialSum (joint (table F u)) univ (order n p)| ≤
      price K T (exp 4) * goalRate n p := by
  have z := bonferroni (population_safe law.std fac) u r.pos
  rw [population_hits law.std fac] at z
  refine z.trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos (exp_pos 4) (order n p))
  have t := generating_bound ku law fac loc qu (exp_nonneg 4)
  rw [←cover_sum] at t
  refine le_trans (b:=price K T (exp 4)) ?_ ?_
  · refine le_trans ?_ t
    rw [layer,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (subset_univ (univ.powersetCard (order n p))) (fun J _ _ =>
        cover_nn (table_nn F u) (exp_nonneg 4) J))
    exact sum_le_sum fun I hi => by rw [cover,(mem_powersetCard.mp hi).2]
  rw [mul_comm ((exp 4)^_),mul_assoc]
  exact le_mul_of_one_le_right (Real.exp_nonneg _) order_rate

theorem population_diagonal (kp : 0 < κ) (ku : 0 < K) (ep : 0 < η)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (pos : located p q η δ K) (r : Regime n p M κ) (ca : central η a) :
    let u := inverse (rowsOf F) a
    q ≤ u ∧ |partialSum (joint (table F u)) univ (order n p) - a| ≤
      price K T (exp 4) * goalRate n p ∧
    ∀ I, |joint (table F u) I| ≤ joint (table F q) I := by
  have g := population_gate kp ku ep law fac loc pos
  have e := g.at_level ca
  have qu := (g.start (ca.1.trans_eq e.symm)).le
  refine ⟨qu,?_,?_⟩
  · have t := population_error ku law fac loc r qu
    rw [e,abs_sub_comm] at t
    exact t
  intro I
  rw [abs_of_nonneg (joint_nn (table_nn _ _) _),joint_eq,joint_eq]
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  exact measureReal_mono fun x hx j hj => qu.trans_lt (hx j hj)

end SparseRank
end Counts
end HD44.Six
