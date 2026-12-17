import SelfNormalized.Section814TiltStrip
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Tail
variable {n p:ℕ}
set_option maxHeartbeats 1700000

def mu (x : Rows n p) (j : Fin p) := (∑i,x i j)/n
def norm (a : ℝ) := 2/√(1+a^2)
def design (x : Rows n p) (j : Fin p) (i : Fin n) := norm (mu x j)*(x i j-mu x j)
def trim (x : Rows n p) (j : Fin p) (H : ℝ) (i : Fin n) :=
  if |x i j|≤H then design x j i else 0
def row (x : Rows n p) (w : Vec n) (j : Fin p) (i : Fin n) := design x j i * w i

theorem norm_pos (a : ℝ) : 0 < norm a := by unfold norm; positivity

theorem design_le (x : Rows n p) (j : Fin p) (i : Fin n) :
    |design x j i| ≤ 2*(1+|x i j|) := by
  let a := mu x j
  have h : |a| ≤ √(1+a^2) := by rw [←sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by linarith)
  have g : 1 ≤ √(1+a^2) := by simpa using sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg a) : 1 ≤ 1+a^2)
  change |norm a * (x i j-a)| ≤ _
  rw [abs_mul,abs_of_pos (norm_pos _),norm,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [abs_sub (x i j) a,h,mul_le_mul_of_nonneg_right g (abs_nonneg (x i j))]

theorem row_le {x : Rows n p} {w : Vec n} {B : ℝ} (hw : ∀i, |w i|≤B) (j : Fin p) (i : Fin n) :
    |row x w j i| ≤ 2*(1+|x i j|)*B := by
  rw [row,abs_mul]
  exact mul_le_mul (design_le x j i) (hw i) (abs_nonneg _) (by positivity)

theorem clean_size [NeZero n] (P:ProbabilityMeasure (Vec p)) (j:Fin p)
    {H M κ K:ℝ} (ho:1≤H) (loss:M/H^2≤1/8) (data:dataClass P M κ K)
    (x:Rows n p) (good:x∉centerGramBad P j H) :
    3/4*(n:ℝ) ≤ (boundedRows (fun i=>x i j) H).card := by
  let m:=fun h:Fin 3=>blockAverage univ (fun y:Vec p=>affineFeature H h (y j)) x
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have dev(h:Fin 3):|m h-(∫y:Vec p,(y j)^h.val ∂(P:Measure (Vec p)))|≤1/4:=by
    let z:=∫y:Vec p,affineFeature H h (y j) ∂(P:Measure (Vec p))
    have one:|m h-z|<1/8:=lt_of_not_ge fun b=>good ⟨h,b⟩
    have two:=affineFeature_bias P j h ho (data.1 j).2.2.1 (data.1 j).2.2.2
    have id:m h-(∫y:Vec p,(y j)^h.val ∂(P:Measure (Vec p)))=
       (m h-z)+(z-∫y:Vec p,(y j)^h.val ∂(P:Measure (Vec p))):=by ring
    rw [id];exact (abs_add_le ..).trans (by linarith only [one,two,loss])
  have h0:=dev 0
  norm_num [integral_const] at h0
  have z0:3/4≤m 0:=by linarith only [(abs_le.mp h0).1]
  let I:=boundedRows (fun i=>x i j) H
  have id(h:Fin 3):(n:ℝ)*m h=∑i∈I,(x i j)^h.val:=by
    dsimp only [m,blockAverage,affineFeature,I,boundedRows]
    simp only [Finset.sum_filter]
    field_simp
  have h := id 0
  norm_num at h
  change _ ≤ (I.card:ℝ)
  rw [←h];nlinarith only [mul_le_mul_of_nonneg_left z0 np.le]

theorem trim_sq [NeZero n] (P:ProbabilityMeasure (Vec p)) (j:Fin p)
    {H M κ K:ℝ} (ho:1≤H) (loss:M/H^2≤1/8) (data:dataClass P M κ K)
    (x:Rows n p) (good:x∉centerGramBad P j H) :
    2*(n:ℝ) ≤ ∑i,(trim x j H i)^2 := by
  let a := mu x j
  have q := centerGram_good P j ho loss data x good a
  have id : (∑i,(trim x j H i)^2) =
      norm a ^2 * ∑i∈boundedRows (fun i=>x i j) H,(x i j-a)^2 := by
    rw [Finset.mul_sum,boundedRows,Finset.sum_filter]
    refine sum_congr rfl fun i _=>?_
    unfold trim design;split <;> simp [mul_pow,a]
  rw [id]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left q (sq_nonneg _))
  unfold norm;rw [div_pow,sq_sqrt (by positivity)]
  field_simp
  <;> ring

theorem gram [NeZero n] (P:ProbabilityMeasure (Vec p)) (j:Fin p)
    {H M κ K B:ℝ} (ho:1≤H) (loss:M/H^2≤1/8) (data:dataClass P M κ K)
    (x:Rows n p) (good:x∉centerGramBad P j H)
    (w:Vec n) (hw : ∀i, |w i|≤B)
    (hq : |quadQ (trim x j H) w|≤n/8)
    (hl : |linW (trim x j H) w|≤n/8) (a:ℝ) :
    (n:ℝ)/2*(1+a^2) ≤ ∑i∈boundedRows (row x w j) (2*(1+H)*B),(row x w j i-a)^2 := by
  let I := boundedRows (fun i=>x i j) H
  let b := trim x j H
  have bn : 0 ≤ B := (abs_nonneg _).trans (hw 0)
  have sub : I ⊆ boundedRows (row x w j) (2*(1+H)*B) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(row_le hw j i).trans
      (mul_le_mul_of_nonneg_right (by linarith only [(mem_filter.mp hi).2]) bn)⟩
  have eq : (∑i∈I,(row x w j i-a)^2) =
      (∑i,b i^2) + quadQ b w - 2*a*linW b w + I.card*a^2 := by
    rw [show (I.card:ℝ)*a^2 = ∑_i∈I,a^2 by simp]
    simp only [I, boundedRows,Finset.sum_filter,quadQ,linW,Finset.mul_sum,
      ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _=>?_
    unfold b trim row; split <;> ring
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>sq_nonneg _))
  rw [eq]
  have u : 2*a*linW b w ≤ 2*|a| *(n/8) :=
    (le_abs_self _).trans (by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
                              exact mul_le_mul_of_nonneg_left hl (by positivity))
  have q : 2*(n:ℝ) ≤ ∑i,b i^2 := trim_sq P j ho loss data x good
  have t : 3/4*(n:ℝ) ≤ I.card := clean_size P j ho loss data x good
  have v := mul_le_mul_of_nonneg_right t (sq_nonneg a)
  have e : 0 ≤ 1+a^2-2*|a| := by nlinarith only [sq_nonneg (|a|-1),sq_abs a]
  change |quadQ b w| ≤ _ at hq
  nlinarith only [v,u,q,(abs_le.mp hq).1,mul_nonneg (Nat.cast_nonneg n) e,
    mul_nonneg (Nat.cast_nonneg n) (sq_nonneg a),Nat.cast_nonneg (α:=ℝ) n]
end OrdinaryWildThreeHalves.Section811.Tail
