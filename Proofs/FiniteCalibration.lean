import Self_Normalized_Bootstrap

open Set Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open Experiments
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Uniform proportion of the finite table satisfying a predicate. -/
def freq (P:ι→Prop):ℝ := by
  classical
  exact (∑ i, if P i then (1:ℝ) else 0)/(Fintype.card ι:ℝ)

theorem freq_mono {P Q:ι→Prop} (h: ∀i, P i → Q i) : freq P ≤ freq Q := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _; by_cases hp:P i
  · simp [hp,h i hp]
  · simp [hp]; split <;> norm_num

theorem freq_univ (P:ι→Prop) (h:∀i,P i): freq P=1 := by
  classical
  simp [freq,h, (Nat.cast_pos.mpr Fintype.card_pos : 0<(Fintype.card ι:ℝ)).ne']

theorem freq_empty (P:ι→Prop) (h:∀i,¬P i): freq P=0 := by
  classical
  simp [freq,h]

def tableQuantile (v:ι→ℝ) (a:ℝ):ℝ := sInf {t:ℝ | a ≤ freq (fun i=>v i≤t)}

/-- A finite table has a gap immediately to the left of any fixed statistic,
even when the statistic itself has an arbitrarily large atom. -/
theorem left_gap (v:ι→ℝ) (m:ℝ): ∃t:ℝ, t<m ∧ ∀i, (v i<m ↔ v i≤t) := by
  classical
  let U:Finset ℝ := (Finset.univ.image v).filter (·<m)
  by_cases hn:U.Nonempty
  · refine ⟨U.max' hn,(Finset.mem_filter.mp (U.max'_mem hn)).2,?_⟩
    intro i; constructor
    · intro hi
      apply Finset.le_max'
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hi⟩
    · exact fun h=>h.trans_lt ((Finset.mem_filter.mp (U.max'_mem hn)).2)
  · refine ⟨m-1,by linarith,?_⟩
    intro i
    have no:¬v i<m:=fun h=>hn ⟨v i,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,h⟩⟩
    constructor
    · intro h;exact (no h).elim
    · intro h;linarith

/-- Exact tie convention for a lower quantile of a finite table. -/
theorem le_tableQuantile_iff (v:ι→ℝ) {a:ℝ} (a0:0<a) (a1:a≤1) (m:ℝ):
    m≤tableQuantile v a ↔ freq (fun i=>v i<m)<a := by
  classical
  let l:=Finset.univ.inf' Finset.univ_nonempty v
  let u:=Finset.univ.sup' Finset.univ_nonempty v
  have non:({t:ℝ | a ≤ freq (fun i=>v i≤t)}).Nonempty:=
    ⟨u, by change a≤freq _; rw [freq_univ _ (fun i=> Finset.le_sup' v (Finset.mem_univ i))];exact a1⟩
  have bound:BddBelow {t:ℝ | a ≤ freq (fun i=>v i≤t)}:=by
    refine ⟨l,?_⟩;intro t ht; by_contra! h
    have he:=freq_empty (fun i=>v i≤t) (fun i=>not_le.mpr (lt_of_lt_of_le h (Finset.inf'_le v (Finset.mem_univ i))))
    change a≤freq _ at ht;linarith
  constructor
  · intro h; by_contra! hh
    obtain ⟨t,tm,he⟩:=left_gap v m
    have eq:freq (fun i=>v i<m)=freq (fun i=>v i≤t):=congrArg freq (funext fun i=>propext (he i))
    have hq:tableQuantile v a≤t:=csInf_le bound (show a≤freq _ by rwa [←eq])
    linarith
  · intro h
    apply le_csInf non
    intro t ht; by_contra! tm
    have he:=freq_mono (fun i (hvi:v i≤t)=>lt_of_le_of_lt hvi tm)
    exact (not_le_of_gt h) (le_trans ht he)

def leftRank {n p:ℕ}[NeZero n][NeZero p](s:Target)(x:Rows n p):ℝ :=
  empirical x {y|maximum s y<maximum s x}

theorem empirical_direct_order {n p:ℕ}[NeZero n][NeZero p](s:Target)(x:Rows n p){a:ℝ}(ha:0<a)(ha':a≤1):
    empiricalSingle s x a ↔ leftRank s x<a := by
  classical
  exact le_tableQuantile_iff (fun i:Fin n→Fin n=>maximum s (selected x i)) ha ha' (maximum s x)

theorem empirical_calibration_curve {n p:ℕ}[NeZero n][NeZero p](s:Target)(x:Rows n p){b:ℝ}(hb:0<b)(hb':b≤1):
    outerCoverage empirical s x b=empirical x {y | leftRank s y<b} := by
  unfold outerCoverage
  apply congrArg (empirical x)
  ext y
  exact empirical_direct_order s y hb hb'

theorem empirical_double_order {n p:ℕ}[NeZero n][NeZero p](s:Target)(x:Rows n p){η:ℝ}(h0:0<η)(h1:η≤1)(a:ℝ):
    empiricalDouble s x η a ↔ leftRank s x < calibratedLevel empirical s x η a := by
  have hb:=AlgorithmBridge.calibrated_rank_mem empirical s x h1 a
  apply empirical_direct_order <;> linarith [hb.1,hb.2]

end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.empirical_double_order
