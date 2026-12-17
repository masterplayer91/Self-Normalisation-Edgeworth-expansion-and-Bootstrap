import DoubleDrawRoots
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open PolynomialJoint Experiments EmpiricalProbability Occupancy Real
variable {n p : ℕ}

variable {t s A : ℝ}

lemma spike_sum (S : Finset (Fin n)) (r : Pick n) (v : Fin n → ℝ)
    (h : ∀ i, |v i| ≤ unitMark S i*A) :
    |∑ i, v (r i)| ≤ copies S r * A := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [copies,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => h (r i)

lemma entry_lower (w : Fin n → ℝ) (k : Fin n) : |w k| ≤ denom w := by
  rw [← Real.sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (Finset.single_le_sum (f:=fun i => (w i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k))

theorem inner_retained (H : RangeOK n t s A) (x v : Fin n → ℝ) (f g : Pick n)
    (h : Clean t x f g) (S : Finset (Fin n))
    (hv : ∀ i, |v i| ≤ unitMark S i*A)
    (cf : copies S f ≤ 192*t) (cg : copies S (f ∘ g) ≤ 192*t)
    (k : Fin n) (hit : |v (f (g k))| = A) :
    |columnRoot (adjusted (fun i => x (f i)+v (f i))
        (fun i => x (f (g i))+v (f (g i))))| ≤ s := by
  let y := fun i => x (f i)+v (f i)
  let z := fun i => x (f (g i))+v (f (g i))
  have ht := H.ht
  have hp := H.pa
  have ha := H.ap
  have cap := H.cap
  have hfy : |∑ i, y i| ≤ noiseSize n t + 192*t*A :=
    close_sum (x ∘ f) (v ∘ f) _ _ h.first.linear
      ((spike_sum S f v hv).trans (mul_le_mul_of_nonneg_right cf ha.le))
  have hfz : |∑ i, z i| ≤ noiseSize n t + 192*t*A :=
    close_sum (x ∘ (f ∘ g)) (v ∘ (f ∘ g)) _ _ h.second.linear
      ((spike_sum S (f ∘ g) v hv).trans (mul_le_mul_of_nonneg_right cg ha.le))
  have off : |offset y| ≤ A/4 := by
    apply size_adj H.hn
    refine hfy.trans ?_
    have a : 192*t ≤ n/8 := by linarith
    have b : (n:ℝ)/8 ≤ n/8 * A := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith [mul_le_mul_of_nonneg_right a ha.le,H.err]
  have den : A/2 ≤ denom (adjusted y z) := by
    refine le_trans ?_ (entry_lower _ k)
    have r := abs_sub_le (v (f (g k))) (z k) 0
    rw [sub_zero,sub_zero,hit,show v (f (g k)) - z k = -x (f (g k)) by unfold z; ring,abs_neg] at r
    have q := abs_sub_le (z k) (offset y) 0
    rw [sub_zero,sub_zero] at q
    unfold adjusted
    linarith [h.peak (f (g k))]
  apply root_upper _ H.sp
  rw [total_adj H.hn]
  refine (abs_sub _ _).trans ((add_le_add hfz hfy).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left den H.sp.le)
  have a : 384*t+1 ≤ s/2 := by linarith [H.ts]
  linarith [mul_le_mul_of_nonneg_right a ha.le,H.spike,H.er]

lemma recenter (hn : 0<n) (x : Fin n → ℝ) (f g : Pick n) :
    empiricalColumn (fun i => x (f i) - offset x) g =
      columnRoot (adjusted (x ∘ f) (x ∘ (f ∘ g))) := by
  unfold empiricalColumn
  congr 1
  funext i
  unfold adjusted offset
  simp only [Function.comp_apply,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp

lemma shift_abs (a : ℝ) (ha : 0<a) (c : RareColumns.Cell) (hc : c ≠ 0) :
    |shift a c| = a := by
  simp [shift,hc,abs_of_pos ha,apply_ite abs]

lemma drop_big (n : ℕ) {t s A : ℝ} (H : RangeOK n t s A) (z : recordSpace n)
    (f g : Pick n) (clean : ∀ j, Clean t (z.2 j) f g)
    (one : single z.1) (miss : ¬ hits (marked z) f) :
    s < outerScore (size_pos n) abs (data A z) f := by
  unfold hits at miss
  push_neg at miss
  obtain ⟨i,hi,miss⟩ := miss
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
  let v (k : Fin n) := shift A (z.1 j k)
  have zero (k : Fin n) (hk : k ≠ i) : v k = 0 := by
    have h : z.1 j k = 0 := by_contra fun e => hk (one j i k hj e)
    simp [v,h,shift]
  have amount : |∑ k, v k| = A := by
    rw [Finset.sum_eq_single i]
    · exact shift_abs A H.ap _ hj
    · exact fun k _ hk => zero k hk
    · simp
  have big : s < |empiricalColumn (data A z j) f| :=
    outer_big H (z.2 j) v f g (clean j) amount (fun k => zero _ (miss k))
  unfold outerScore
  exact big.trans_le (Finset.le_sup' (fun k => |empiricalColumn (data A z k) f|) (Finset.mem_univ j))

lemma keep_small (n : ℕ) {t s A : ℝ} (H : RangeOK n t s A) (z : recordSpace n)
    (f g : Pick n) (clean : ∀ j, Clean t (z.2 j) f g)
    (cf : copies (marked z) f ≤ 192*t) (cg : copies (marked z) (f ∘ g) ≤ 192*t)
    (kept : survives (marked z) f g) :
    outerScore (size_pos n) abs (fun j k => selected (rows (data A z)) f k j) g ≤ s := by
  unfold outerScore
  apply Finset.sup'_le
  intro j _
  change |empiricalColumn (fun i => (data A z j) (f i) - offset (data A z j)) g| ≤ s
  rw [recenter H.hn]
  let v (k : Fin n) := shift A (z.1 j k)
  by_cases hm : ∃ i, z.1 j (f i) ≠ 0
  · obtain ⟨i,hj⟩ := hm
    have hi : f i ∈ marked z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj⟩
    obtain ⟨k,hk⟩ := kept _ hi ⟨i,rfl⟩
    have hh : |v (f (g k))| = A := by
      rw [hk]; exact shift_abs A H.ap _ hj
    have hv (l : Fin n) : |v l| ≤ unitMark (marked z) l*A := by
      by_cases hx : z.1 j l = 0
      · have hp : 0 ≤ unitMark (marked z) l := by unfold unitMark; split <;> norm_num
        simpa [v,shift,hx] using mul_nonneg hp H.ap.le
      · have hl : l ∈ marked z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hx⟩
        rw [show |v l| = A from shift_abs A H.ap _ hx,unitMark,if_pos hl,one_mul]
    exact inner_retained H (z.2 j) v f g (clean j) _ hv cf cg k hh
  · push_neg at hm
    have a : data A z j ∘ f = z.2 j ∘ f := by
      funext i
      simp [data,shift,hm]
    have b : data A z j ∘ (f ∘ g) = z.2 j ∘ (f ∘ g) :=
      congrArg (fun u => u ∘ g) a
    rw [a,b]
    exact inner_clean H _ f g (clean j)
end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.inner_retained
#print axioms SelfNormalized.PrepivotFailure.drop_big
#print axioms SelfNormalized.PrepivotFailure.keep_small
