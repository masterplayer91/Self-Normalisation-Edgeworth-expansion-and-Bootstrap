import HD44.Discard
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 1600000
variable {n p : ℕ} {a b C L M K κ η δ ρ : ℝ} {P : RowLaw p}

def faceSize (C L M : ℝ) := L^2*(1+C*M)
def allCost (C L M : ℝ) := 2*L + 11*L*faceSize C L M

/-- A convenient convention for a localized strip in the proof note:
use distance / p inside the fixed central neighborhood and 1 elsewhere.
Both signs of a column can be represented by the smaller distance. -/
def facePrice (n : ℕ) (L : ℝ) (ω : Weights p C) (y : Vec p) :=
  (L^2/p)*rowPrice n ω y

def hit (L : ℝ) (ω : Weights p C) (d : Rows n p → ℝ) : Set (Rows n p) :=
  {x | d x ≤ ∑ i, facePrice n L ω (x i)}

/-- Cube of the retained large-entry contribution of one column.
This is the point where the sixth power appears in the new argument. -/
theorem cube_sum (A : Finset (Fin n)) (x : Fin n → ℝ) (hn : ∀ i, 0 ≤ x i) :
    (∑ i ∈ A,x i)^3 ≤ (A.card:ℝ)^2 * ∑ i ∈ A, (x i)^3 := by
  by_cases e : A = ∅
  · simp [e]
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)
  let s := ∑ i ∈ A, x i
  let u := s / (A.card:ℝ)
  have un : 0 ≤ u := div_nonneg (sum_nonneg (fun i _ => hn i)) hp.le
  have st : s = A.card*u := (mul_div_cancel₀ s hp.ne').symm
  have h (i : Fin n) : (3*u^2)*x i ≤ x i^3 + 2*u^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (x i-u)) (add_nonneg (hn i) (by positivity : 0 ≤ 2*u))]
  have t := sum_le_sum (s:=A) (fun i _ => h i)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at t
  change (3*u^2)*s ≤ _ at t
  rw [st] at t
  have v : (A.card:ℝ)*u^3 ≤ ∑ i ∈ A, x i^3 := by linarith only [t]
  change s^3 ≤ _
  rw [st,mul_pow,show (A.card:ℝ)^3 = (A.card:ℝ)^2 * A.card by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left v (sq_nonneg _)

theorem tail_cubic (A : Finset (Fin n)) (x : Fin n → ℝ) (u : ℝ) :
    (∑ i ∈ A,u^2*x i^2)^3 ≤ (A.card:ℝ)^2 * u^6 * ∑ i ∈ A,x i^6 := by
  apply (cube_sum A (fun i => u^2*x i^2) (fun _ => by positivity)).trans_eq
  rw [mul_assoc]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

variable [NeZero n] [NeZero p]

theorem one_face (mom : Sixth (P:Measure (Vec p)) M)
    (mn : 0 ≤ M) (cn : 0 ≤ C) (lp : 0 < L)
    (ω : Weights p C) {d : Rows n p → ℝ}
    (strip : StripTest P d (faceSize C L M*goalRate n p/p) L) :
    (sample P n).real (hit L ω d) ≤ 11*L*(faceSize C L M*goalRate n p/p) := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have fp : 0 < faceSize C L M := by unfold faceSize; positivity
  have z := row_mean (n:=n) mom mn ω
  have fpos : ∀ y, 0 ≤ facePrice n L ω y :=
    fun _ => mul_nonneg (by positivity) (row_nn _ _)
  have fm : Measurable (facePrice n L ω) := by unfold facePrice rowPrice;fun_prop
  have cap : n * (∫ y,facePrice n L ω y ∂(P:Measure (Vec p))) ≤
      faceSize C L M*goalRate n p / p := by
    unfold facePrice
    rw [integral_const_mul, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z.2
      (Nat.cast_nonneg n)) (by positivity : 0 ≤ L^2/(p:ℝ))).trans_eq ?_
    rw [← mul_assoc (n:ℝ),cost_id]
    unfold faceSize
    ring
  exact cross_toll (div_pos (mul_pos fp goal_pos) pp) lp.le strip fm fpos
    (z.1.const_mul _) le_rfl cap

theorem union_faces (mom : Sixth (P:Measure (Vec p)) M)
    (mn : 0 ≤ M) (cn : 0 ≤ C) (lp : 0 < L)
    (ω : Fin p → Weights p C) (d : Fin p → Rows n p → ℝ)
    (strip : ∀ j,StripTest P (d j) (faceSize C L M*goalRate n p/p) L) :
    (sample P n).real (⋃ j, hit L (ω j) (d j)) ≤
    11*L*(faceSize C L M*goalRate n p) := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum (fun j _ =>
     one_face mom mn cn lp (ω j) (strip j))).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

/-- The unresolved analytic inputs, corresponding to Sections 3--9.
The compare field uses arbitrary nearby deterministic levels at each x.
No fitted quantile or coverage probability of the rule is an input. -/
structure Inputs (P : RowLaw p) (n : ℕ) (a M C L : ℝ) where
  ref : Set (Rows n p)
  bad : Set (Rows n p)
  d : Fin p → Rows n p → ℝ
  weights : Fin p → Weights p C
  common : Weights p C
  h : Rows n p → ℝ
  g : Rows n p → ℝ
  law : |(sample P n).real ref - a| ≤ L*goalRate n p
  exception : (sample P n).real bad ≤ L*goalRate n p
  strips : ∀ j, StripTest P (d j) (faceSize C L M*goalRate n p/p) L
  first : ∀ x, x ∉ bad → LocalFit Wild45.W₁ x a
    (h x + 2*g x) (L * budget n 0 common x)
  second : ∀ x, x ∉ bad → LocalFit Wild45.W₂ x a
    (h x + (16/5)*g x) (L * budget n 0 common x)
  compare : ∀ x, x ∉ bad → (∀ j, x ∉ hit L (weights j) (d j)) →
    ∀ u : ℝ, |u-(a-h x)| ≤ 9*(L*budget n 0 common x) →
      (rawRank x ≤ u ↔ x ∈ ref)

theorem pointwise (mom : Sixth (P:Measure (Vec p)) M)
    (mn : 0 ≤ M) (cn : 0 ≤ C) (lp : 0 < L) (t : Inputs P n a M C L) :
    |coverage P (method (n:=n)) a - a| ≤ allCost C L M * goalRate n p := by
  let E := ⋃ j,hit L (t.weights j) (t.d j)
  have price := union_faces mom mn cn lp t.weights t.d t.strips
  have eq : ∀ x, x ∉ t.bad ∪ E → (method x a ↔ x ∈ t.ref) := by
    intro x hx
    have ok : x ∉ t.bad := fun l => hx (Or.inl l)
    have far : ∀ j,x ∉ hit L (t.weights j) (t.d j) :=
      fun j h => hx (Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩))
    apply t.compare x ok far (calibrated x a)
    refine cancel x (g:=t.g x) (mul_pos lp (budget_pos le_rfl t.common x)) ?_
    obtain ⟨e,f,_,_⟩ := Wild45.actual_moments
    unfold paired
    rw [e,f,show (3:ℝ)-1=2 by norm_num,show (21:ℝ)/5-1=16/5 by norm_num]
    exact ⟨t.first x ok,t.second x ok⟩
  have ht := event_bound (E:={x|method x a}) t.law eq
  refine ht.trans ((add_le_add le_rfl ((measureReal_union_le t.bad E).trans
    (add_le_add t.exception price))).trans_eq ?_)
  unfold allCost; ring

def Analytic (η M κ K b ρ C L δ : ℝ) : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < δ →
  ∀ P : RowLaw p, Laws P M κ K b ρ →
    ∀ a ∈ Set.Icc η (1-η), Nonempty (Inputs P n a M C L)

/-- The moment assumption in Laws is the sixth moment only.
Analytic is a hypothesis, not a postulated proof. -/
theorem theorem44_of_estimates (ep : 0 < η) (eu : η < 1/2)
    (mn : 0 ≤ M) (cn : 0 ≤ C) (lp : 0 < L) (dp : 0 < δ)
    (analysis : Analytic η M κ K b ρ C L δ) : Target η M κ K b ρ := by
  have fp : 0 < faceSize C L M := by unfold faceSize; positivity
  have cp : 0 < allCost C L M := by unfold allCost; positivity
  refine ⟨max (allCost C L M) δ⁻¹,cp.trans_le (le_max_left _ _),?_⟩
  intro m k mnz knz Q law
  by_cases h : goalRate m k < δ
  · apply csSup_le
    · exact ⟨_,η,⟨le_rfl,by linarith⟩,rfl⟩
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨t⟩ := analysis m k h Q law r hr
    exact (pointwise law.mom mn cn lp t).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) goal_pos.le)
  · refine (small_sample Q ep eu).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) goal_pos.le))
    rw [← div_eq_inv_mul]
    exact (one_le_div dp).mpr (le_of_not_gt h)
end HD44.Six
