import MixSmoothUniform
import MixSplitInject
import MixR28Ratio
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient CutProjection ShiftedInversion MeasureTheory Real Filter Finset OperatorCylinder
open scoped BigOperators Topology
variable {p k n m s : ℕ} {q M b ρ L σ ε K : ℝ}
set_option maxHeartbeats 900000

def boundary (I : Set ℝ) (a : Bool) : ℝ := if a then sInf I else sSup I

theorem between {I : Set ℝ} (hi : I.OrdConnected) {x y : ℝ} (hx : x ∈ I) (hy : y ∉ I) :
    ∃ a, (x ≤ boundary I a ∧ boundary I a ≤ y) ∨
      (y ≤ boundary I a ∧ boundary I a ≤ x) := by
  rcases le_total x y with h|h
  · have yu : y ∈ upperBounds I := by
      intro z hz
      exact le_of_not_ge fun zy => hy (hi.out hx hz ⟨h,zy⟩)
    exact ⟨false, Or.inl ⟨le_csSup ⟨y,yu⟩ hx,csSup_le ⟨x,hx⟩ yu⟩⟩
  · have yl : y ∈ lowerBounds I := by
      intro z hz
      exact le_of_not_ge fun zy => hy (hi.out hz hx ⟨zy,h⟩)
    exact ⟨true, Or.inr ⟨le_csInf ⟨x,hx⟩ yl,csInf_le ⟨y,yl⟩ hx⟩⟩

theorem crosses {I : Set ℝ} (hi : I.OrdConnected) {x y : ℝ}
    (diff : ¬ (x ∈ I ↔ y ∈ I)) : ∃ a, |y - boundary I a| ≤ |y-x| := by
  have aux {a : ℝ} (h : (x ≤ a ∧ a ≤ y) ∨ (y ≤ a ∧ a ≤ x)) :
      |y-a| ≤ |y-x| := by
    rcases h with ⟨h,k⟩|⟨h,k⟩
    · rw [abs_of_nonneg (by linarith : 0 ≤ y-a),abs_of_nonneg (by linarith : 0 ≤ y-x)]
      linarith
    · rw [abs_of_nonpos (by linarith : y-a ≤ 0),abs_of_nonpos (by linarith : y-x ≤ 0)]
      linarith
  by_cases hx : x ∈ I
  · obtain ⟨a,h⟩ := between hi hx (show y ∉ I by tauto)
    exact ⟨a,aux h⟩
  · obtain ⟨a,h⟩ := between hi (show y ∈ I by tauto) hx
    exact ⟨a,aux h.symm⟩

def strip (j : Fin p) (g : ℝ → ℝ) (ε : ℝ) : Set (V (p+p)) :=
  {z | |z (Fin.castAdd p j) - g (z (Fin.natAdd p j))| ≤ ε}

theorem strip_meas (j : Fin p) (g : ℝ → ℝ) (mg : Measurable g) (ε : ℝ) :
    MeasurableSet (strip j g ε) := measurableSet_le
  (((measurable_pi_apply _).sub (mg.comp (measurable_pi_apply _))).abs) measurable_const

def faceAt (n : ℕ) (w : State p) (j : Fin p) (a z : ℝ) :=
  a*Shield.denom (w.2 j+stepSize n*z)-w.1 j

theorem faceAt_meas (n : ℕ) (w : State p) (j : Fin p) (a : ℝ) : Measurable (faceAt n w j a) :=
  (measurable_const.mul (Shield.measurable.comp (measurable_const.add
    (measurable_const.mul measurable_id)))).sub_const _

def scoreAt (n : ℕ) (w : State p) (z : V (p+p)) : Vec p :=
  fun j => (w.1 j+z (Fin.castAdd p j))/Shield.denom (w.2 j+stepSize n*z (Fin.natAdd p j))

theorem scoreAt_meas (n : ℕ) (w : State p) : Measurable (scoreAt n w) := by
  apply measurable_pi_lambda;intro j
  exact (measurable_const.add (measurable_pi_apply _)).div
    (Shield.measurable.comp (measurable_const.add (measurable_const.mul (measurable_pi_apply _))))

theorem near_face (kn : 0 ≤ K)
    (ratio : ∀ t ε : ℝ, |ε| ≤ 1 → |Shield.denom (t+ε)/Shield.denom t-1| ≤ K*|ε|)
    {v e d A : ℝ} (h : |d| ≤ ε) (sm : ε ≤ 1) (hv : |v| ≤ A) (he : |e| ≤ ε)
    {t a : ℝ} (near : |(v+e)/Shield.denom (t+d)-a| ≤
        |(v+e)/Shield.denom (t+d)-v/Shield.denom t|) :
    |v+e - a*Shield.denom (t+d)| ≤ ε+A*(K*ε) := by
  have ep := Shield.pos (t+d)
  have r := (ratio t d (h.trans sm)).trans (mul_le_mul_of_nonneg_left h kn)
  have n := mul_le_mul_of_nonneg_right near (abs_nonneg (Shield.denom (t+d)))
  rw [←abs_mul,←abs_mul] at n
  rw [sub_mul,div_mul_cancel₀ _ ep.ne',sub_mul,div_mul_cancel₀ _ ep.ne'] at n
  apply n.trans
  rw [show v+e-v/Shield.denom t*Shield.denom (t+d) =
    e-v*(Shield.denom (t+d)/Shield.denom t-1) by ring]
  apply (abs_sub ..).trans
  rw [abs_mul]
  exact add_le_add he (mul_le_mul hv r (abs_nonneg _) ((abs_nonneg _).trans hv))

def tubes (n : ℕ) (w : State p) (I : Fin p → Set ℝ) (δ : ℝ) :=
  ⋃ i : Fin p, ⋃ a : Bool, strip i (faceAt n w i (boundary (I i) a)) δ

theorem tubes_meas (n : ℕ) (w : State p) (I : Fin p → Set ℝ) (δ : ℝ) :
    MeasurableSet (tubes n w I δ) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    strip_meas _ _ (faceAt_meas _ _ _ _) _

theorem crosses_tubes (np : 0 < n) (kn : 0 ≤ K)
    (ratio : ∀ t ε : ℝ, |ε| ≤ 1 → |Shield.denom (t+ε)/Shield.denom t-1| ≤ K*|ε|)
    (w : State p) (I : Fin p → Set ℝ) (hi : ∀ j, (I j).OrdConnected)
    (x e : V (p+p)) (he : ‖e‖ ≤ ε) (sm : ε ≤ 1) {A : ℝ}
    (bd : ∀ j, |w.1 j + x (Fin.castAdd p j)| ≤ A)
    (diff : ¬ ((∀ j, scoreAt n w x j ∈ I j) ↔ (∀ j, scoreAt n w (x+e) j ∈ I j))) :
    x+e ∈ tubes n w I (ε+A*(K*ε)) := by
  have ne : ∃ j, ¬(scoreAt n w x j ∈ I j ↔ scoreAt n w (x+e) j ∈ I j) := by
    by_contra! h
    exact diff (forall_congr' h)
  obtain ⟨j,hj⟩ := ne
  obtain ⟨a,ha⟩ := crosses (hi j) hj
  have abs (l : Fin (p+p)) : |e l| ≤ ε := (norm_le_pi_norm e l).trans he
  have sh : |stepSize n * e (Fin.natAdd p j)| ≤ ε := by
    rw [abs_mul,abs_of_nonneg (by unfold stepSize; positivity : 0 ≤ stepSize n)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (step_le_one np)).trans (abs _)
  apply Set.mem_iUnion.mpr;refine ⟨j, Set.mem_iUnion.mpr ⟨a,?_⟩⟩
  let i := Fin.castAdd p j
  let l := Fin.natAdd p j
  change |(x+e) i - (boundary (I j) a * Shield.denom (w.2 j + stepSize n*(x+e) l)-w.1 j)| ≤ _
  simp only [scoreAt,Pi.add_apply,mul_add,←add_assoc] at ha
  rw [Pi.add_apply,Pi.add_apply,mul_add,←add_assoc,show x i+e i-(boundary (I j) a *
    Shield.denom (w.2 j+stepSize n*x l+stepSize n*e l)-w.1 j) =
    w.1 j+x i+e i-boundary (I j) a*Shield.denom (w.2 j+stepSize n*x l+stepSize n*e l) by ring]
  exact near_face kn ratio sh sm (bd j) (abs _) ha

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.crosses_tubes
