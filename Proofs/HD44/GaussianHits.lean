import HD44.GaussianProjection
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

def marginAt (Y : Rows n p) (u : ℝ) : Vec p := fun j => u * (columnNorm Y j / √(n:ℝ))

def hits (Y : Rows n p) (u : ℝ) (I : Finset (Fin p)) : ℝ :=
  (stdPi (Fin n)).real {z | ∀ j ∈ I, u < |linCol Y j z|}

def dataMap (Y : Rows n p) (I : Finset (Fin p)) (i : I) (k : Fin n) :=
  Y k i.val / √(n:ℝ)

omit [NeZero p] [NeZero n] in
theorem data_cov (Y : Rows n p) (i j : I) :
    ∑ k, dataMap Y I i k * dataMap Y I j k = gram Y i j / n := by
  simp only [dataMap,div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _),←sum_div,gram]

omit [NeZero p] in
theorem hit_project (sy : safe Y) (u : ℝ) (z : Vec n) (i : I) :
    u < |linCol Y i z| ↔ marginAt Y u i < |project (dataMap Y I) z i| := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have cn : 0 < columnNorm Y i := lt_of_le_of_ne (Real.sqrt_nonneg _) (sy i).symm
  have e : project (dataMap Y I) z i = (∑ k, z k * Y k i) / √(n:ℝ) := by
    change (∑ k, dataMap Y I i k * z k) = _
    rw [sum_div]
    exact sum_congr rfl fun k _ => by unfold dataMap; ring
  rw [e,linCol,abs_div,abs_of_pos cn,lt_div_iff₀ cn,marginAt,abs_div,
    abs_of_pos (Real.sqrt_pos.mpr np),←mul_div_assoc,div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr np)]

/-- Equality of the fitted intersection probability and its smaller Gaussian
representation. This holds regardless of the rank outside the selected set. -/
theorem hits_eq (sy : safe Y) (u : ℝ)
    (matchG : ∀ i ∈ I, ∀ j ∈ I, (G * G.transpose) i j = gram Y i j / n) :
    hits Y u I = (freq p).real {z | ∀ j ∈ I, marginAt Y u j < |G.mulVec z j|} := by
  let B : I → Fin p → ℝ := fun i k => G i k
  have cv (i j : I) : ∑ k, dataMap Y I i k * dataMap Y I j k = ∑ k, B i k * B j k := by
    rw [data_cov, ←matchG i i.property j j.property, Matrix.mul_apply]; rfl
  let D := {z : EuclideanSpace ℝ I | ∀ i : I, marginAt Y u i < |z i|}
  have dm : MeasurableSet D := by
    rw [show D = ⋂ i : I, {z : EuclideanSpace ℝ I | marginAt Y u i < |z i|} by ext; simp [D]]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      (((measurable_pi_apply i).comp (EuclideanSpace.equiv I ℝ).continuous.measurable).abs)
  have e := congrArg (fun μ : Measure (EuclideanSpace ℝ I) => μ D)
    (same_block_law (dataMap Y I) B cv)
  dsimp only at e
  rw [Measure.map_apply (project_meas _) dm, Measure.map_apply (project_meas _) dm] at e
  have e1 : project (dataMap Y I) ⁻¹' D = {z | ∀ j ∈ I, u < |linCol Y j z|} := by
    ext z
    change (∀ i : I, marginAt Y u i < |project (dataMap Y I) z i|) ↔ _
    simp only [←hit_project sy,Set.mem_setOf_eq,Subtype.forall]
  have e2 : project B ⁻¹' D = {z | ∀ j ∈ I, marginAt Y u j < |G.mulVec z j|} := by
    ext z
    change (∀ i : I, marginAt Y u i < |G.mulVec z i|) ↔ _
    simp only [Subtype.forall,Set.mem_setOf_eq]
  rw [e1,e2] at e
  exact congrArg ENNReal.toReal e

theorem hits_le (sy : safe Y) (u : ℝ)
    (matchG : ∀ i ∈ I, ∀ j ∈ I, (G * G.transpose) i j = gram Y i j / n) :
    hits Y u I ≤ ∑ σ : I → Bool, |normalMass G I σ (marginAt Y u) 0| := by
  rw [hits_eq sy u matchG]
  refine le_trans (measureReal_mono ?_) ((measureReal_iUnion_fintype_le
    (fun σ : I → Bool => orth G I σ (marginAt Y u))).trans ?_)
  · intro z hz
    let σ : I → Bool := fun i => decide (0 ≤ G.mulVec z i)
    apply Set.mem_iUnion.mpr
    refine ⟨σ,?_⟩
    intro j hj
    by_cases h : 0 ≤ G.mulVec z j
    · simpa [signVec,hj,σ,h,abs_of_nonneg h] using hz j hj
    · simpa [signVec,hj,σ,h,abs_of_neg (lt_of_not_ge h)] using hz j hj
  · apply sum_le_sum
    intro σ _
    apply le_trans _ (le_abs_self _)
    simp [normalMass,orth]

end SparseRank
end Counts
end HD44.Six
