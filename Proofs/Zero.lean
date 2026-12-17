import EdgeResidual
noncomputable section
namespace SelfNormalized.CubicWord
open Specification Experiments MomentJets ProjectionDisk SkewCancellation MeasureTheory Real
open scoped BigOperators
private theorem cubic_agreement {p:ℕ} (P:RowLaw p) {q M:ℝ} (hq:3≤q) (hm:momentBound P q M) :
    agreement 3 P P := by
  apply self_agreement P (by norm_num) (M:=1+M)
  intro i
  have bd (x:Vec p) : |x i|^(3:ℝ)≤1+|x i|^q := by
    by_cases h:1≤|x i|
    · linarith [rpow_le_rpow_of_exponent_le h hq]
    · linarith [rpow_le_one (abs_nonneg _) (le_of_not_ge h) (by norm_num : (0:ℝ)≤3),rpow_nonneg (abs_nonneg (x i)) q]
  have im : Integrable (fun x:Vec p=>|x i|^(3:ℝ)) (P:Measure _) :=
    ((integrable_const (μ:=(P:Measure (Vec p))) (1:ℝ)).add (hm i).1).mono'
      (((measurable_pi_apply i).abs.pow_const (3:ℝ)).aestronglyMeasurable)
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)];exact bd x)
  refine ⟨im,?_⟩
  have hh := integral_mono im ((integrable_const (μ:=(P:Measure (Vec p))) (1:ℝ)).add (hm i).1) bd
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) (hm i).1,integral_const,measureReal_univ_eq_one,one_smul] at hh
  exact hh.trans (add_le_add_left (hm i).2 _)

private theorem odd_through_three {p} (P : RowLaw p)
    (hc : ∀ i, (∫ x : Vec p, x i ∂(P : Measure _))=0)
    (ht : ∀ i j k, (∫ x : Vec p, x i*x j*x k ∂(P : Measure _))=0) :
    SkewCancellation.oddRawZero P 3 := by
  intro K hK ho
  match K with
  | [] => simp at ho
  | [i] => simpa [raw] using hc i
  | [_,_] => simp at ho
  | [i,j,k] => simpa [raw,mul_assoc] using ht i j k
  | _::_::_::_::_ => simp at hK

private theorem mixed_zero {p D} {P : RowLaw p} (ha : agreement D P P)
    (ho : oddRawZero P D) (K : List (Fin p)) (w : List (Slot p))
    (hd : K.length+weight w ≤ D) (hp : (K.length+weight w)%2=1) :
    (∫ x, mixed K w x ∂(P : Measure (Vec p))) = 0 := by
  induction w generalizing K with
  | nil =>
    have he : mixed K [] = raw K := by funext x; simp [mixed]
    rw [he]
    exact ho K (by simpa [weight] using hd) (by simpa [weight] using hp)
  | cons j w ih =>
    cases j with
    | inl i =>
      have he : mixed K (.inl i :: w) = mixed (i::K) w := by
        funext x; simp [mixed,raw,feature]; ring
      rw [he]
      apply ih <;> simp [weight,degree] at hd hp ⊢ <;> omega
    | inr i =>
      have hl : (i::i::K).length + weight w ≤ D := by simp [weight,degree] at hd ⊢; omega
      have hs : K.length + weight w ≤ D := by simp at hl; omega
      have pl : ((i::i::K).length + weight w)%2=1 := by simp [weight,degree] at hp ⊢; omega
      have ps : (K.length + weight w)%2=1 := by simp at pl; omega
      have he : mixed K (.inr i :: w) = (fun x => mixed (i::i::K) w x - mixed K w x) := by
        funext x; simp [mixed,raw,feature]; ring
      rw [he,integral_sub (agreement_mixed ha _ _ hl).1 (agreement_mixed ha _ _ hs).1,ih _ hl pl,ih _ hs ps,sub_zero]

theorem rawOdd {p} (P:RowLaw p) {q M:ℝ} (q3:3≤q) (mom:momentBound P q M) (std:standardRows P)
    (third:∀i j k, (∫x:Vec p,x i*x j*x k ∂(P:Measure _))=0)
    (w:List (Slot p)) (lo:RowCoefficient.grade degree w≤3) (odd:RowCoefficient.grade degree w%2=1):
    RowCoefficient.raw P w.get=0:=by
  have a:=cubic_agreement P q3 mom
  have o:=odd_through_three P (fun j=>(std j).1) third
  have z:=mixed_zero a o [] w (by simpa [weight,RowCoefficient.grade] using lo) (by simpa [weight,RowCoefficient.grade] using odd)
  have eq:(fun x:Vec p=>OperatorCylinder.mix w.get x)=mixed [] w:=by
    funext x; simp [OperatorCylinder.mix,mixed,raw,←List.prod_ofFn,←List.map_ofFn,Function.comp_def]
  unfold RowCoefficient.raw;rw [eq,z,zero_div]
theorem zeroExpansion {p} (P:RowLaw p) {q M:ℝ} (q3:3≤q) (mom:momentBound P q M) (std:standardRows P)
    (third:∀i j k,(∫x:Vec p,x i*x j*x k ∂(P:Measure _))=0)
    (A:Fin p→Fin p→ℝ) (B:Set (Vec p)) (n:ℕ):expansion P A B 2 n=gaussianBoundary A B 0:=by
  apply SkewCancellation.twoTerm_zero_skew (cubic_agreement P q3 mom)
  exact odd_through_three P (fun j=>(std j).1) third
end SelfNormalized.CubicWord
namespace SelfNormalized.RowCoefficient
open Specification Experiments Real MeasureTheory
open scoped BigOperators
theorem genuineCubicZero {p} (P:RowLaw p) {q M:ℝ} (q3:3≤q) (mom:momentBound P q M) (std:standardRows P)
    (third:∀i j k,(∫x:Vec p,x i*x j*x k ∂(P:Measure _))=0) (w:List (Slot p)):genuine P 2 w=0:=by
  have odd (k:ℕ) (z:List (Slot p)) (low:grade degree z≤3) (o:grade degree z%2=1):
      wordPower (fun v=>raw P v.get) k z=0:=by
    induction k generalizing z with
    | zero=>by_cases e:z=[] <;> simp [wordPower,e,grade] at o ⊢
    | succ k ih=>
      rw [wordPower];apply Finset.sum_eq_zero;intro i _
      have dg:=gradeCut z i
      by_cases a:grade degree (z.take i)%2=1
      · rw [CubicWord.rawOdd P q3 mom std third _ (by omega) a];simp
      · rw [ih _ (by omega) (by omega),mul_zero]
  unfold genuine
  split
  · rename_i deg
    rw [cw,logRowExact,if_pos rfl]
    apply Finset.sum_eq_zero;intro k _
    rw [odd _ _ (by omega) (by omega),mul_zero]
  · rfl

/-- At vanishing joint skewness, the exponentiated cubic-free expansion
remains valid without the restriction n ≤ τ³, including L much larger
than n^(1/3). There is no term involving the cubic scale. -/
theorem zeroPhysicalWord {p} (P:RowLaw p) (n m:ℕ) {q τ M H:ℝ}
    (lo:3≤q) (hi:q≤4) (ht:1≤τ) (hM:0≤M) (hp:0≤H) (mom:momentBound P q M)
    (std:standardRows P) (third:∀i j k,(∫x:Vec p,x i*x j*x k ∂(P:Measure _))=0)
    (small:(n:ℝ)*τ^(-q)≤1) (w:List (Slot p)):
    let t:=(32*(1+M))*(τ*H)
    let v:=(n:ℝ)*τ^(-q)
    let f:=scaled n H (remainderLog P (clippedLaw P τ))
    |wordExp f m w-(if w=[] then 1 else 0)|≤exp 1*2^w.length*w.length*v*t^(grade degree w):=by
  intro t v f
  let g:=fun _:List (Slot p)=>(0:ℝ)
  have z (u:List (Slot p)): genuine P 2 u=0:=genuineCubicZero P lo mom std third u
  have tp:0≤t:=by dsimp [t];positivity
  have v0:0≤v:=mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (by linarith) _)
  have delta (u:List (Slot p)): |f u|≤v*t^(grade degree u):=by
    have b:=(logResidual P std 2 1 (q:=q) (τ:=τ) (H:=H) (by simpa using lo) (by simpa using hi)
      ht hM hp mom (by norm_num) (by simpa using one_le_pow₀ ht (n:=3)) u).2
    simp only [scaled,Nat.cast_one,one_mul,z,mul_zero,sub_zero] at b
    change |(n:ℝ)*H^(grade degree u)*remainderLog P (clippedLaw P τ) u|≤_
    rw [mul_assoc,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)).trans_eq (by dsimp only [v,t];ring)
  have b:=exponentialDifference f g t v tp v0 (fun u _=>by
    have e:=delta u
    have mp:=mul_le_mul_of_nonneg_right small (pow_nonneg tp (grade degree u))
    refine ⟨e.trans (by simpa using mp),?_,?_⟩
    · simpa [g] using pow_nonneg tp (grade degree u)
    · simpa [g] using e) m w
  have zs (k:ℕ):wordPower g (k+1) w=0:=by
    rw [wordPower];simp [g]
  have zp:wordExp g m w=if w=[] then 1 else 0:=by
    rw [wordExp,Finset.sum_range_succ'];simp [zs,wordPower,g]
  simpa [zp] using b
end SelfNormalized.RowCoefficient
