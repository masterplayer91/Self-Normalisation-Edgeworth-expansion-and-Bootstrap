import SelfNormalized.Section835Damping
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {M : ℝ}

theorem damped_invert {S V W : ℝ}
    (dp : 0 < D) (wp : 0 < W) (vw : V ≤ W)
    (right : √(D/W)*S-(√(D/W))^2*V < 9*D)
    (left : -√(D/W)*S-(-√(D/W))^2*V < 9*D) :
    S^2 ≤ 100*D*W := by
  let s := √(D/W)
  have r : s^2 = D/W := sq_sqrt (by positivity)
  have u : s^2*V ≤ D :=
    (mul_le_mul_of_nonneg_left vw (sq_nonneg _)).trans_eq (by rw [r];field_simp)
  have d : |s*S| ≤ 10*D := by
    change s*S-s^2*V < 9*D at right
    change -s*S-(-s)^2*V < 9*D at left
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [sq_abs,mul_pow,r,div_mul_eq_mul_div,div_le_iff₀ wp] at h
  apply le_of_mul_le_mul_left _ dp
  linarith only [h]

def scoreBad (f : Ω → ℝ) (M D : ℝ) (L : ℕ) : Set (Fin n → Ω) :=
  {x | (∑ i,f (x i)^2) ≤ (L:ℝ) ∧
    100*D*(1+n*M+∑ i,f (x i)^2) < (∑ i,f (x i))^2}

theorem scoreBad_prob (P : ProbabilityMeasure Ω) (f : Ω → ℝ)
    (fm : Measurable f) (fi : Integrable f (P:Measure Ω))
    (sq : Integrable (fun z => f z ^ 2) (P:Measure Ω))
    (zero : (∫ z,f z ∂(P:Measure Ω)) = 0)
    (cap : (∫ z,f z ^ 2 ∂(P:Measure Ω)) ≤ M)
    (mn : 0 ≤ M) (dp : 0 < D) (L : ℕ) :
    (sample P n).real (scoreBad f M D L) ≤ ((L:ℝ)+1)*(2*exp (-9*D)) := by
  let S := sample P n
  let bad := fun (s : ℝ) => {x : Fin n → Ω |
    9*D ≤ s*(∑ i,f (x i))-s^2*((∑ i,f (x i)^2)+n*M)}
  let W := fun i : Fin (L+1) => 1+n*M+(i.val:ℝ)
  let t := fun i => √(D/W i)
  have sub : scoreBad (n:=n) f M D L ⊆ ⋃ i, bad (t i) ∪ bad (-t i) := by
    intro x hx
    obtain ⟨a,b⟩ := hx
    let v := ∑ i,f (x i)^2
    have vn : 0 ≤ v := sum_nonneg (fun _ _ => sq_nonneg _)
    have l : ⌊v⌋₊ ≤ L := by exact_mod_cast (Nat.floor_le vn).trans a
    let i : Fin (L+1) := ⟨⌊v⌋₊,Nat.lt_succ_of_le l⟩
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    by_contra no
    have v1 : v+n*M ≤ W i := by
      change v+n*M ≤ 1+n*M+(⌊v⌋₊:ℝ)
      linarith only [Nat.lt_floor_add_one v]
    have v2 : W i ≤ 1+n*M+v := add_le_add le_rfl (Nat.floor_le vn)
    have wp : 0 < W i := by unfold W; positivity
    exact (not_le.mpr b) ((damped_invert (S:=∑ i,f (x i)) dp wp v1
      (lt_of_not_ge (fun h => no (Or.inl h))) (lt_of_not_ge (fun h => no (Or.inr h)))).trans
      (mul_le_mul_of_nonneg_left v2 (by positivity)))
  have b (s : ℝ) : S.real (bad s) ≤ exp (-9*D) := by
    rw [neg_mul]
    exact damped_sum P f fm fi sq zero cap s _
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have h (i : Fin (L+1)) : S.real (bad (t i) ∪ bad (-t i)) ≤ 2*exp (-9*D) :=
    (measureReal_union_le ..).trans ((add_le_add (b _) (b _)).trans_eq (by ring))
  refine (sum_le_sum (fun i _ => h i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

#print axioms scoreBad_prob
end OrdinaryWildThreeHalves.Calibration.Endpoints
