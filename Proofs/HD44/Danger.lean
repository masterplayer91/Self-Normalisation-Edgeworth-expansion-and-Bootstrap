import HD44.Restore
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

def lowFail (y z : Rows n p) (s η : ℝ) :=
  ¬ (safe y ∧ cubeRank y s ≤ η ∧ safe z ∧ cubeRank z s ≤ η)

def activeFail (x y z : Rows n p) (s : ℝ) (j : Fin p) :=
  j ∈ changed x ∧ (s < |component y j| ∨ s < |component z j|)

def penalty (K : ℝ) (j : Fin p) (x : Rows n p) :=
  excess K (cutoff n p) j x + exp K * number (cutoff n p) j x

variable [NeZero n] [NeZero p] {x : Rows n p} {ν : ProbabilityMeasure ℝ}

theorem sum_penalty (K : ℝ) (x : Rows n p) :
    (∑ j,penalty K j x)/p = charge K x + removed x := by
  unfold penalty excess charge removed colAvg
  rw [←add_div,←sum_add_distrib]
  congr 1; apply sum_congr rfl;intros;ring

theorem penalty_mean (kn : 0 ≤ K) (mn : 0 ≤ M)
    (mom : Sixth (P:Measure (Vec p)) M) (sm : M*goalRate n p ≤ 1) (rs : goalRate n p ≤ 1)
    (j : Fin p) :
    (∫ x,penalty K j x ∂sample P n) ≤ (coeff K M + exp K*M)*goalRate n p := by
  have a := higher_marks P (mark_meas j) K kn (mark_bit j)
    (cut_freq (n:=n) mom j) (mul_nonneg mn goal_pos.le) sm
  change (∫ x,excess K (cutoff n p) j x ∂sample P n) ≤ _ at a
  unfold penalty
  rw [integral_add (extra_int kn P j) ((num_int P j).const_mul _),integral_const_mul,num_exact]
  refine (add_le_add a (mul_le_mul_of_nonneg_left (cut_freq mom j) (exp_nonneg K))).trans ?_
  have q : 0 ≤ coeff K M := by unfold coeff;positivity
  have z := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (goal_pos (n:=n) (p:=p)).le rs) q
  unfold coeff at *
  linarith only [z]

theorem combine_risk {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (X Y Z : E → Rows n p)
    (low : μ.real {q | lowFail (Y q) (Z q) s η} ≤ b) (e : Fin p → ℝ)
    (high : ∀ j,μ.real {q | activeFail (X q) (Y q) (Z q) s j} ≤ e j) :
    μ.real {q | ¬bothStable (changed (X q)) s η (Y q) (Z q)} ≤ b + ∑ j,e j := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add low ((measureReal_iUnion_fintype_le _).trans (sum_le_sum (fun j _ => high j)))))
  intro q nq
  by_contra h
  have l : ¬lowFail (Y q) (Z q) s η := fun t => h (Or.inl t)
  obtain ⟨ys,yb,zs,zb⟩ := not_not.mp l
  have hi (j) : ¬activeFail (X q) (Y q) (Z q) s j :=
    fun w => h (Or.inr (Set.mem_iUnion.mpr ⟨j,w⟩))
  exact nq ⟨⟨ys,fun j hj => le_of_not_gt fun z => hi j ⟨hj,Or.inl z⟩,yb⟩,
    ⟨zs,fun j hj => le_of_not_gt fun z => hi j ⟨hj,Or.inr z⟩,zb⟩⟩

def fitTails (ν : ProbabilityMeasure ℝ) (x : Rows n p) (K J s η : ℝ) :=
  (sample ν n).real {w | lowFail (weighted x w) (weighted (trim x) w) s η} ≤ J*goalRate n p ∧
  ∀ j,(sample ν n).real {w | activeFail x (weighted x w) (weighted (trim x) w) s j} ≤
    J * penalty K j x /p

def obsTails (P : RowLaw p) (n : ℕ) (K J s η : ℝ) :=
  (sample P n).real {x | lowFail x (trim x) s η} ≤ J*goalRate n p ∧
  ∀ j,(sample P n).real {x | activeFail x x (trim x) s j} ≤
    J * (∫ x,penalty K j x ∂sample P n)/p

variable {J : ℝ}
theorem fitted_risk (ht : fitTails ν x K J s η) :
    (sample ν n).real (danger x s η) ≤ J*(goalRate n p + (charge K x + removed x)) := by
  refine (combine_risk (sample ν n) (fun _ => x) (weighted x) (weighted (trim x)) ht.1
    (fun j => J * penalty K j x /p) ht.2).trans_eq ?_
  rw [←sum_div,←mul_sum,mul_div_assoc,sum_penalty];ring

theorem obs_risk (ht : obsTails P n K J s η) (jp : 0 ≤ J) (kn : 0 ≤ K) (mn : 0 ≤ M)
    (mom : Sixth (P:Measure (Vec p)) M) (sm : M*goalRate n p ≤ 1) (rs : goalRate n p ≤ 1) :
    (sample P n).real {x | ¬bothStable (changed x) s η x (trim x)} ≤
      J*(1+coeff K M+exp K*M)*goalRate n p := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  refine (combine_risk (sample P n) id id trim ht.1
    (fun j => J * ((∫ x,penalty K j x ∂sample P n))/p) ht.2).trans ?_
  refine (add_le_add le_rfl (sum_le_sum fun j _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (penalty_mean kn mn mom sm rs j) jp) pp.le)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ pp.ne'];ring

end HD44.Six
