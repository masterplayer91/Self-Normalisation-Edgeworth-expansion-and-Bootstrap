import HD44.Cut44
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

/-- Fourth Taylor coefficient and third Taylor coefficient. -/
def delta4 (f : ℝ → ℝ) (h : ℝ) :=
  (f (2*h) + f (-(2*h)) - 4*(f h + f (-h)) + 6*f 0)/(24*h^4)
def delta3 (f : ℝ → ℝ) (h : ℝ) :=
  (f (2*h) - f (-(2*h)) - 2*(f h - f (-h)))/(12*h^3)
def delta33 (f : ℝ → ℝ → ℝ) (h : ℝ) :=
  delta3 (fun s => delta3 (f s) h) h

theorem fourth_exact {h : ℝ} (hn : h ≠ 0) (a b c d e f : ℝ) :
    delta4 (fun s => a+b*s+c*s^2+d*s^3+e*s^4+f*s^5) h = e := by
  unfold delta4
  field_simp
  ring

theorem third_exact {h : ℝ} (hn : h ≠ 0) (a b c d e : ℝ) :
    delta3 (fun s => a+b*s+c*s^2+d*s^3+e*s^4) h = d := by
  unfold delta3
  field_simp
  ring

theorem delta3_power {h : ℝ} (hn : h ≠ 0) (j : ℕ) (le : j ≤ 3) (a : ℝ) :
    delta3 (fun s => a*s^j) h = if j = 3 then a else 0 := by
  interval_cases j <;> norm_num [delta3] <;> (try field_simp) <;> ring_nf
  all_goals simp

theorem mixed_exact {h : ℝ} (hn : h ≠ 0) (i j : ℕ) (le : i+j ≤ 6) (a : ℝ) :
    delta33 (fun s t => a*s^i*t^j) h = if i = 3 ∧ j = 3 then a else 0 := by
  unfold delta33
  by_cases lj : j ≤ 3
  · simp_rw [delta3_power hn j lj]
    by_cases eq : j = 3
    · subst j
      simpa using delta3_power hn i (by omega) a
    simp [eq,delta3]
  have hi : i < 3 := by omega
  have fac (s : ℝ) : delta3 (fun t => a*s^i*t^j) h =
      delta3 (fun t => a*t^j) h * s^i := by unfold delta3;ring
  simp_rw [fac]
  rw [delta3_power hn i hi.le]
  simp [hi.ne]

def mesh (k : ℕ) := (1:ℝ)/(k+1)
theorem mesh_pos (k : ℕ) : 0 < mesh k := by unfold mesh;positivity
theorem mesh_zero : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- A measurable extension. The extension is only used away from the domain
of convergence. Taking all coordinates together preserves linear identities. -/
def convergesOn (d : ℕ → Sheet p) : Prop :=
  ∀ I, ∃ v, Tendsto (fun k => d k I) atTop (𝓝 v)
def jointLimit (d : ℕ → Sheet p) : Sheet p :=
  fun I => if convergesOn d then limsup (fun k => d k I) atTop else 0

theorem jointLimit_spec {d : ℕ → Sheet p} {f : Sheet p}
    (h : ∀ I, Tendsto (fun k => d k I) atTop (𝓝 (f I))) : jointLimit d = f := by
  have ok : convergesOn d := fun I => ⟨_,h I⟩
  funext I
  rw [jointLimit,if_pos ok,(h I).limsup_eq]

theorem jointLimit_meas {Ω : Type*} [MeasurableSpace Ω] {d : Ω → ℕ → Sheet p}
    (dm : ∀ k I, Measurable fun z => d z k I) (I : Finset (Fin p)) :
    Measurable fun z => jointLimit (d z) I := by
  have ok : MeasurableSet {z | convergesOn (d z)} := by
    unfold convergesOn
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun J => measurableSet_exists_tendsto
      (l:=atTop) (fun k => dm k J)
  exact Measurable.ite ok (Measurable.limsup (fun k => dm k I)) measurable_const

def tally (n : ℕ) (f : Sheet p) := partialSum f univ (order n p)

theorem tally_meas {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Sheet p}
    (fm : ∀ I, Measurable fun z => f z I) :
    Measurable fun z => tally n (f z) := by
  unfold tally partialSum layer
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul
    (Finset.measurable_sum _ fun I _ => fm I)

theorem jointLimit_zero (d : ℕ → Sheet p) (z : ∀ k, tally n (d k) = 0) :
    tally n (jointLimit d) = 0 := by
  by_cases ok : convergesOn d
  · have u (I) : Tendsto (fun k => d k I) atTop (𝓝 (jointLimit d I)) := by
      obtain ⟨v,h⟩ := ok I
      rwa [jointLimit,if_pos ok,h.limsup_eq]
    have v : Tendsto (fun k => tally n (d k)) atTop (𝓝 (tally n (jointLimit d))) := by
      unfold tally partialSum layer
      exact tendsto_finset_sum _ fun i _ => tendsto_const_nhds.mul
        (tendsto_finset_sum _ fun I _ => u I)
    exact tendsto_nhds_unique v (by simp_rw [z];exact tendsto_const_nhds)
  simp [jointLimit,ok,tally,partialSum,layer]

theorem jointLimit_empty {d : ℕ → Sheet p} (h : ∀ k, d k ∅ = 0) :
    jointLimit d ∅ = 0 := by
  by_cases ok : convergesOn d
  · rw [jointLimit,if_pos ok]
    exact (show Tendsto (fun k => d k ∅) atTop (𝓝 0) by
      simp_rw [h];exact tendsto_const_nhds).limsup_eq
  rw [jointLimit,if_neg ok]

/-- Only layers retained in inclusion-exclusion participate in a joint limit.
Larger blocks may have singular covariance. -/
def activeLimit (n : ℕ) (d : ℕ → Sheet p) := jointLimit (fun k => truncateAt n (d k))

theorem activeLimit_spec {d : ℕ → Sheet p} {f : Sheet p}
    (h : ∀ I, I.card ≤ order n p → Tendsto (fun k => d k I) atTop (𝓝 (f I))) :
    activeLimit n d = truncateAt n f := by
  apply jointLimit_spec
  intro I
  by_cases hi : I.card ≤ order n p
  · simpa only [truncateAt,if_pos hi] using h I hi
  simp only [truncateAt,if_neg hi]
  exact tendsto_const_nhds

theorem activeLimit_meas {Ω : Type*} [MeasurableSpace Ω] {d : Ω → ℕ → Sheet p}
    (dm : ∀ k I, Measurable fun z => d z k I) (I : Finset (Fin p)) :
    Measurable fun z => activeLimit n (d z) I := by
  apply jointLimit_meas
  intro k J
  by_cases hi : J.card ≤ order n p
  · simpa only [truncateAt,if_pos hi] using dm k J
  simp only [truncateAt,if_neg hi]
  exact measurable_const

theorem activeLimit_zero (d : ℕ → Sheet p) (z : ∀ k, tally n (d k) = 0) :
    tally n (activeLimit n d) = 0 := by
  apply jointLimit_zero
  intro k
  unfold tally partialSum layer
  refine Eq.trans (b:=tally n (d k)) ?_ (z k)
  unfold tally partialSum layer
  apply sum_congr rfl
  intro l hl
  congr 1
  exact sum_congr rfl fun I hi => if_pos ((mem_powersetCard.mp hi).2.le.trans
    (Nat.le_of_lt_succ (mem_range.mp hl)))

theorem activeLimit_empty {d : ℕ → Sheet p} (h : ∀ k, d k ∅ = 0) :
    activeLimit n d ∅ = 0 := by
  apply jointLimit_empty
  intro k
  simp [truncateAt,h]

end SparseRank
end Counts
end HD44.Six
