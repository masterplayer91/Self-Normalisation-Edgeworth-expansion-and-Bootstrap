import SelfNormalized.Section823RunHeat
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
set_option maxHeartbeats 1000000
variable {n p : ℕ}

open Filter
open scoped Topology
namespace Heat
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- Ordered pairs here correspond to the symmetric matrix directions
(eᵢeⱼᵀ + eⱼeᵢᵀ)/2. Thus off-diagonal entries occur twice with half weight. -/
abbrev Pair (ι : Type*) := ι × ι

/-- Two permutations taking the ordinary pairing to the crossed ones. -/
def cross : Pair ι × Pair ι ≃ Pair ι × Pair ι where
  toFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  invFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def cycle : Pair ι × Pair ι ≃ Pair ι × Pair ι where
  toFun z := ((z.1.1,z.2.2),(z.1.2,z.2.1))
  invFun z := ((z.1.1,z.2.1),(z.2.2,z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Only the two required symmetries of the fourth derivative are used. -/
def PairSymm (K : Pair ι → Pair ι → ℝ) : Prop :=
  ∀ i j k l, K (i,k) (j,l) = K (i,j) (k,l) ∧ K (i,l) (j,k) = K (i,j) (k,l)

theorem pairing_sum (K : Pair ι → Pair ι → ℝ) (sym : PairSymm K)
    (C : Pair ι → ℝ) :
    (∑ i, ∑ j, C (i.1,j.1)*C (i.2,j.2) * K i j) =
      (∑ i, ∑ j, C i*C j * K i j) ∧
    (∑ i, ∑ j, C (i.1,j.2)*C (i.2,j.1) * K i j) =
      (∑ i, ∑ j, C i*C j * K i j) := by
  let g := fun z : Pair ι × Pair ι => C z.1 * C z.2 * K z.1 z.2
  have p := (cross (ι:=ι)).sum_comp g
  have q := (cycle (ι:=ι)).sum_comp g
  have pc (z : Pair ι × Pair ι) : g (cross z) =
      C (z.1.1,z.2.1)*C (z.1.2,z.2.2) * K z.1 z.2 := by
    exact congrArg (fun t => C (z.1.1,z.2.1)*C (z.1.2,z.2.2)*t)
      (sym z.1.1 z.1.2 z.2.1 z.2.2).1
  have qc (z : Pair ι × Pair ι) : g (cycle z) =
      C (z.1.1,z.2.2)*C (z.1.2,z.2.1) * K z.1 z.2 := by
    exact congrArg (fun t => C (z.1.1,z.2.2)*C (z.1.2,z.2.1)*t)
      (sym z.1.1 z.1.2 z.2.1 z.2.2).2
  simp_rw [pc] at p
  simp_rw [qc] at q
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type g] at p q
  exact ⟨p,q⟩

def cumulant (M : Pair ι → Pair ι → ℝ) (C : Pair ι → ℝ) (i j : Pair ι) : ℝ :=
  M i j - C i*C j - C (i.1,j.1)*C (i.2,j.2) - C (i.1,j.2)*C (i.2,j.1)

/-- Reduce the full three-pairing fourth cumulant under a symmetric
test tensor, retaining its factor 1/24. -/
theorem fourth_cumulant (K : Pair ι → Pair ι → ℝ) (sym : PairSymm K)
    (M : Pair ι → Pair ι → ℝ) (C : Pair ι → ℝ) :
    (∑ i, ∑ j, cumulant M C i j * K i j/24) =
      ∑ i, ∑ j, (M i j - 3*(C i*C j)) * K i j/24 := by
  obtain ⟨h₁,h₂⟩ := pairing_sum K sym C
  simp only [cumulant, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib]
  rw [h₁,h₂]
  simp only [mul_assoc (3:ℝ), ← Finset.mul_sum]
  ring

/-- Full uncollapsed order-two coefficient in ordered pair coordinates.
The three arrays represent the scatter Hessian, the mixed two-numerator
derivative, and the fourth numerator derivative. -/
def fullCoefficient (M : Pair ι → Pair ι → ℝ) (C : Pair ι → ℝ)
    (T U V : Pair ι → Pair ι → ℝ) (common : ℝ) :=
  common + ∑ i, ∑ j,
    ((M i j - C i*C j)*T i j/2 + (M i j - C i*C j)*U i j/2 +
    cumulant M C i j*V i j/24)

/-- If the mixed and fourth derivatives are expressed using heat
coordinates, the uncollapsed tensor formula agrees with iidCoefficient.
No restrictions on the tensors M and C are needed. -/
theorem full_to_iid (H : Jet E) (e : Pair ι → E) (M : Pair ι → Pair ι → ℝ)
    (C : Pair ι → ℝ) (U V : Pair ι → Pair ι → ℝ) (common : ℝ)
    (sym : PairSymm V)
    (mixed : ∀ i j, U i j = 2 * st H (e i) (e j))
    (fourth : ∀ i j, V i j = 4 * ss H (e i) (e j)) :
    fullCoefficient M C (fun i j => tt H (e i) (e j)) U V common =
      iidCoefficient H e M C common := by
  unfold fullCoefficient iidCoefficient
  simp only [Finset.sum_add_distrib]
  rw [fourth_cumulant V sym, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mixed, fourth, iidTerm]
  ring

/-- The complete pairing calculation and constant-diagonal cancellation
at the level of integrated derivatives. Only the two heat relations and
the symmetries relating crossed pairings enter the conversion. -/
theorem full_recovery (F : E × E → ℝ) (S : E) (a : ℝ)
    (smooth : ContDiffAt ℝ 2 F (S,S)) (level : ∀ᶠ T in 𝓝 S, F (T,T) = a)
    (e : Pair ι → E) (M : Pair ι → Pair ι → ℝ) (C : Pair ι → ℝ)
    (U V : Pair ι → Pair ι → ℝ) (common : ℝ) (sym : PairSymm V)
    (mixed : ∀ i j, U i j = 2 * st (fderiv ℝ (fderiv ℝ F) (S,S)) (e i) (e j))
    (fourth : ∀ i j, V i j = 4 * ss (fderiv ℝ (fderiv ℝ F) (S,S)) (e i) (e j)) :
    let H := fderiv ℝ (fderiv ℝ F) (S,S)
    fullCoefficient M C (fun i j => tt H (e i) (e j)) U V common =
      (8*wildCoefficient H e M common 3 - 5*wildCoefficient H e M common (21/5))/3 := by
  dsimp only
  rw [full_to_iid _ _ _ _ _ _ _ sym mixed fourth]
  exact coefficient_identity F S a smooth level e M C common

end Heat
end SelfNormalized.TwoRunBounds
end
