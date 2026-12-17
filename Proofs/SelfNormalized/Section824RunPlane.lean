import SelfNormalized.Section824RunTail
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

variable {Ω : Type*} {d : ℕ} {α : ℝ}

def degreeSlots (p r : ℕ) : Finset (Fin (liftDim p 4)) :=
  Finset.univ.filter (fun i => (∑ j, (exponentAt p 4 i j : ℕ)) = r)

/-- Coordinates of one slot embedded in the full coefficient space. -/
def fill (J : Finset (Fin d)) (s : J → ℝ) (i : Fin d) : ℝ :=
  if h : i ∈ J then s ⟨i,h⟩ else 0

theorem fill_continuous (J : Finset (Fin d)) : Continuous (fill J) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ J
  · simp only [fill,dif_pos h]
    exact continuous_apply _
  · simp only [fill,dif_neg h]
    exact continuous_const

theorem fill_energy (J : Finset (Fin d)) (s : J → ℝ) :
    energy (fill J s) = ∑ i : J, (s i)^2 := by
  unfold energy
  rw [← Finset.sum_subset (Finset.subset_univ J) (by
    intro i _ h
    rw [fill,dif_neg h]
    norm_num),← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  rw [fill,dif_pos i.property]

theorem fill_projection (J : Finset (Fin d)) (s : J → ℝ)
    (Y : Fin d → Ω → ℝ) (x : Ω) :
    projection Y (fill J s) x = ∑ i : J, s i * Y i x := by
  unfold projection
  rw [← Finset.sum_subset (Finset.subset_univ J) (by
    intro i _ h
    rw [fill,dif_neg h,zero_mul]),← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  rw [fill,dif_pos i.property]

theorem retained_fill (J : Finset (Fin d)) (s : J → ℝ)
    (Y : Fin d → Ω → ℝ) (x : Fin n → Ω) (D : Finset (Fin n)) (k : Fin n) :
    retained Y x D (normFreq n (fill J s)) k =
      if k ∈ D then 0 else (∑ i : J, s i * Y i (x k)) / √(n:ℝ) := by
  rw [← fill_projection,retained]
  by_cases h : k ∈ D
  · rw [if_pos h,if_pos h]
  rw [if_neg h,if_neg h,projection,projection,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold normFreq
  ring

abbrev Plane (J K : Finset (Fin d)) := (J → ℝ) × (K → ℝ)

def planeEmbedding (J K : Finset (Fin d)) (z : Plane J K) : Frequencies d :=
  (fill J z.1, fill K z.2)

theorem plane_continuous (J K : Finset (Fin d)) : Continuous (planeEmbedding J K) :=
  ((fill_continuous J).comp continuous_fst).prodMk ((fill_continuous K).comp continuous_snd)

def planeEnergy (J K : Finset (Fin d)) (α : ℝ) (z : Plane J K) : ℝ :=
  (∑ i : J, (z.1 i)^2) + (if 1/2 ≤ α then (∑ i : K,(z.2 i)^2) else 0)

theorem plane_energy (J K : Finset (Fin d)) (α : ℝ) (z : Plane J K) :
    pathEnergy α (fill J z.1) (fill K z.2) = planeEnergy J K α z := by
  by_cases h : 1/2 ≤ α
  · rw [pathEnergy_high h,fill_energy,fill_energy,planeEnergy,if_pos h]
  · rw [pathEnergy_low (lt_of_not_ge h),fill_energy,planeEnergy,if_neg h,add_zero]

/-- Pair of slots appropriate to the raw two-run expansion. There is
one linear coordinate per numerator term and one quadratic coordinate
per distinct degree-two monomial. -/
abbrev RankPlane (p : ℕ) := Plane (degreeSlots p 1) (degreeSlots p 2)

/-- No multiplication by the ambient volume is used when integrating
on these lower-dimensional planes. -/
def planeBox (J K : Finset (Fin d)) (n m : ℕ) : Set (Plane J K) :=
  Icc (fun _ : J => -((n:ℝ)^m)) (fun _ => (n:ℝ)^m) ×ˢ
    Icc (fun _ : K => -((n:ℝ)^m)) (fun _ => (n:ℝ)^m)

def planeWindow (J K : Finset (Fin d)) (n m : ℕ) (α δ : ℝ) : Set (Plane J K) :=
  {z ∈ planeBox J K n m | δ*n ≤ planeEnergy J K α z}

theorem planeBox_compact (J K : Finset (Fin d)) (n m : ℕ) :
    IsCompact (planeBox J K n m) := isCompact_Icc.prod isCompact_Icc

theorem planeWindow_compact (J K : Finset (Fin d)) (n m : ℕ) (α δ : ℝ) :
    IsCompact (planeWindow J K n m α δ) := by
  have h : Continuous (planeEnergy J K α) := by
    by_cases h : 1/2 ≤ α
    · unfold planeEnergy
      simp only [if_pos h]
      fun_prop
    · unfold planeEnergy
      simp only [if_neg h]
      fun_prop
  exact (planeBox_compact J K n m).inter_right (isClosed_le continuous_const h)

theorem planeBox_volume (J K : Finset (Fin d)) (n m : ℕ) :
    volume.real (planeBox J K n m) =
      (2:ℝ)^(J.card+K.card) * (n:ℝ)^(m*(J.card+K.card)) := by
  have eq (L : Finset (Fin d)) :
      volume.real (Icc (fun _ : L => -((n:ℝ)^m)) (fun _ => (n:ℝ)^m)) =
        (2*(n:ℝ)^m)^L.card := by
    have le : (fun _ : L => -((n:ℝ)^m)) ≤ (fun _ => (n:ℝ)^m) :=
      fun _ => neg_le_self (by positivity)
    rw [measureReal_def,Real.volume_Icc_pi_toReal le]
    simp [sub_neg_eq_add,←two_mul]
  change ((volume : Measure (J → ℝ)).prod volume).real (planeBox J K n m) = _
  rw [planeBox,measureReal_prod_prod,eq,eq,←pow_add,mul_pow,pow_mul (n:ℝ)]

end SelfNormalized.TwoRunBounds
end
