import PaperVerified

noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification MeasureTheory Set Real
open scoped BigOperators

def cube {p:ℕ} (t:ℝ) : Set (Vec p) := {x| ∀j,|x j|≤t}

theorem cube_rectangle {p:ℕ} (t:ℝ) : isRectangle (cube (p:=p) t) := by
  refine ⟨fun _=>Set.Icc (-t) t,fun _=>inferInstance,?_⟩
  ext x; simp only [cube,mem_setOf_eq,mem_Icc,abs_le]

theorem raw_cube_gaussian (p:ℕ) (hp:0<p) {M κ K b ρ:ℝ}
    (m0:0≤M) (kp:0<κ) (Kp:0<K) (bp:0<b) (r0:0≤ρ) (r1:ρ<1) :
    ∃C:ℝ,0<C ∧ ∀(n:ℕ),0<n → ∀(P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ),
       standardRows P → momentBound P 4 M → spectralBounds P κ K →
       (∀i j,(∑l,A i l*A j l)=correl P i j) → projectedGap P p b ρ →
       ∀t:ℝ, |rectangleMass P n (cube t) - gaussianBoundary A (cube t) 0| ≤ C / (n:ℝ) := by
  obtain ⟨C,cp,ce⟩ := FixedRectangle.fixed_of_central p hp (q:=4) (rank:=1)
    (by norm_num) (by norm_num) m0 kp Kp (by norm_num)
    (fun _ hk _ => FixedDimension.central_population hk (by norm_num) (by norm_num) m0 kp Kp bp r0 r1)
  refine ⟨C,cp,?_⟩
  intro n hn P A std mom spec fac gap t
  have gap' : projectedGap P ⌈(1:ℝ)*(1+log n)⌉₊ b ρ := by
    intro J ne _
    exact gap J ne (by simpa using Finset.card_le_univ J)
  have E := ce n hn P A std mom spec fac gap' (cube t) (cube_rectangle t)
  have symm (x:Vec p) : -x∈cube t ↔ x∈cube t := by simp [cube]
  have odd := CoefficientParity.oddCoefficient_zero P A symm 2 0
  simp only [Nat.mul_zero,zero_add] at odd
  rw [expansion_two_terms,odd,mul_zero,add_zero] at E
  norm_num at E
  exact E

/-- An exactly fitted empirical cube decision is invariant under reflecting
every data row. This identity does not require that the generating law is symmetric. -/
theorem empirical_direct_reflection {n p:ℕ} [NeZero n] [NeZero p]
    (x:Rows n p) (a:ℝ) : empiricalSingle .absolute (-x) a ↔ empiricalSingle .absolute x a := by
  classical
  have cm (w:Rows n p) (j:Fin p) : component (-w) j = -component w j := by
    simp [component,columnNorm,Finset.sum_neg_distrib,neg_div]
  have mx (w:Rows n p) : maximum .absolute (-w)=maximum .absolute w := by
    simp [maximum,coordScore,cm]
  have sel (i:Fin n→Fin n) : selected (-x) i = -selected x i := by
    ext k j; simp [selected,centered,Finset.sum_neg_distrib];ring
  have cdf (t:ℝ) : empirical (-x) {y|maximum .absolute y≤t}=empirical x {y|maximum .absolute y≤t} := by
    simp only [empirical,Set.mem_setOf_eq,sel,mx]
  have cut : cutoff empirical .absolute (-x) a=cutoff empirical .absolute x a := by
    simp only [cutoff,cdf]
  change maximum .absolute (-x) ≤ cutoff empirical .absolute (-x) a ↔ _
  rw [mx,cut];rfl

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.raw_cube_gaussian
#print axioms SelfNormalized.EmpiricalCube.empirical_direct_reflection
