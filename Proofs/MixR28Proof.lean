import MixR28Translate
import MixSplitFinal
import MixSplitFacts
import EndpointShield
/-! A compact smooth approximation of the residual kernel implies the
retained estimate. The approximation uses no signed replacements. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ} {F : State p → ℝ}

def defect (p : ℕ) (C Q : ℝ) : ℕ → ℝ
  | 0 => C
  | k+1 => 2*defect p C Q k + (2*(2^k*C))*(1+p*Q)

theorem defect_nonneg (p k : ℕ) (cn : 0 ≤ C) (qn : 0 ≤ Q) : 0 ≤ defect p C Q k := by
  induction k with
  | zero => exact cn
  | succ k ih => rw [defect]; positivity

theorem iter_error (P R : RowLaw p) {G : State p → ℝ} (hn : 0 < n)
    (m k : ℕ) (mom : momentBound R (m:ℝ) Q) (qn : 0 ≤ Q)
    (f : Reg 0 C F) (g : Reg 0 C G) (u : State p)
    (near : ∀ v, ‖v‖ ≤ (k:ℝ) → |F (u+v) - G (u+v)| ≤ C*stepSize n^m) :
    |(delta P R n)^[k] F u - (delta P R n)^[k] G u| ≤
      defect p C Q k * stepSize n^m := by
  induction k generalizing u with
  | zero => simpa [defect] using near 0 (by simp)
  | succ k ih =>
    have hp := hstep_pos hn
    have dn := defect_nonneg p k f.nonneg qn
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply (translate_error P R hn m mom (iter_zero P R n k f) (iter_zero P R n k g)
      (show 0 ≤ defect p C Q k * stepSize n^m by positivity) u ?_).trans_eq
    · rw [defect]; ring
    intro v hv
    apply ih
    intro w hw
    rw [add_assoc]
    apply near
    push_cast
    exact (norm_add_le _ _).trans (by linarith)

def CompactApprox (n s : ℕ) (C : ℝ) (G : State p → ℝ) : Prop :=
  ∃ F, Reg (3*s) C F ∧ ∀ u, ‖u‖ ≤ (s:ℝ) → |G u - F u| ≤ C*stepSize n^(3*s)

theorem Reg.enlarge {D : ℝ} (h : Reg k C F) (le : C ≤ D) : Reg k D F := by
  induction k generalizing C D F with
  | zero => exact ⟨h.meas,fun x => (h.bound x).trans le⟩
  | succ k ih =>
    exact ⟨fun x => (h.bound x).trans le,h.diff,fun v =>
      ih (h.next v) (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

theorem CompactApprox.enlarge {D : ℝ} (h : CompactApprox n s C F) (le : C ≤ D) :
    CompactApprox n s D F := by
  obtain ⟨G,g,near⟩ := h
  refine ⟨G,g.enlarge le,?_⟩
  intro u hu
  exact (near u hu).trans (mul_le_mul_of_nonneg_right le (by unfold stepSize; positivity))

theorem apply_approx {G : State p → ℝ} (P R : RowLaw p) (hn : 0 < n)
    (ps : standardRows P) (rs : standardRows R) (eq : correl R = correl P)
    (pm : momentBound P 3 M) {T : ℝ} (rm : momentBound R 3 T)
    (mom : momentBound R ((3*s:ℕ):ℝ) Q) (qn : 0 ≤ Q)
    (g : Reg 0 C G) (app : CompactApprox n s C G) :
    |(delta P R n)^[s] G 0| ≤
      (defect p C Q s + C * cost p M T ^ s) * stepSize n^(3*s) := by
  obtain ⟨F,f,near⟩ := app
  have a := iter_error P R hn (3*s) s mom qn g (f.weaken (Nat.zero_le _)) 0
    (by simpa using near)
  have b := iter_bound s hn f P R ps rs eq pm rm 0
  have tri := abs_sub_le ((delta P R n)^[s] G 0) ((delta P R n)^[s] F 0) 0
  rw [sub_zero,sub_zero] at tri
  apply tri.trans
  exact (add_le_add a b).trans_eq (by ring)

def ApproxOn (R : ℕ → ℕ → Prop) (L : ℝ) (p s : ℕ) (q M κ K b ρ : ℝ) : Prop :=
  RowsEstimate p s q M κ K b ρ (fun P A B n C =>
    ∀ i : ℕ, i+s ≤ n → R n i →
      CompactApprox n s C (residual Shield.denom L P A B n i i (n-(i+s))))

def Early (s n i : ℕ) : Prop := (n:ℝ)/4 ≤ ((n-(i+s):ℕ):ℝ)

theorem retained_of_approx {κ K b ρ L : ℝ} (ss : 3 ≤ s) (q3 : 3 ≤ q) (mn : 0 ≤ M)
    (early : ApproxOn (Early s) L p s q M κ K b ρ)
    (late : ApproxOn (fun n i => ¬ Early s n i) L p s q M κ K b ρ) :
    RetainedEstimate Shield.denom L p s q M κ K b ρ := by
  obtain ⟨A,an,a⟩ := early
  obtain ⟨B,bn,z⟩ := late
  let C := 1+A+B
  have cp : 1 ≤ C := by unfold C; linarith
  have cn := zero_le_one.trans cp
  obtain ⟨T,tn,t⟩ := gauss_facts 3 (by norm_num) p
  obtain ⟨Q,qn,u⟩ := gauss_facts ((3*s:ℕ):ℝ) (by positivity) p
  have dn := defect_nonneg p s cn qn
  have kn : 0 ≤ cost p (1+M) T := by unfold cost; positivity
  refine ⟨defect p C Q s + C*cost p (1+M) T ^ s,by positivity,?_⟩
  filter_upwards [a,z] with n hn hz
  intro n2 P U std mom sp fac gap S rect i hi
  have mb : MeasurableSet S := by
    obtain ⟨I,hI,rfl⟩ := rect
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply _) (hI j).measurableSet
  rw [retained_fd Shield.measurable mb L P U hi]
  obtain ⟨rs,eq,rm⟩ := t P U std fac
  refine apply_approx P (gaussLaw U) (by omega) std rs eq (cubicMomentBound P q3 mom) rm
    (u P U std fac).2.2 qn ?_ ?_
  · exact ⟨residual_meas Shield.measurable mb _ _ _ _ _ _ _,
      fun x => (residual_bound _ _ _ _ _ _ _ _ _ x).trans cp⟩
  by_cases e : Early s n i
  · exact (hn n2 P U std mom sp fac gap S rect i hi e).enlarge (by unfold C; linarith)
  · exact (hz n2 P U std mom sp fac gap S rect i hi e).enlarge (by unfold C; linarith)

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.retained_of_approx
