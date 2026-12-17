import OrthantWeight
import Total
import Zero

noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory Real
open scoped BigOperators
open SelfNormalized.Specification SelfNormalized.Experiments SelfNormalized.RowCoefficient
variable {p : ℕ}

def logBudget (P : RowLaw p) (τ x : ℝ) (n : ℕ) : Prop :=
  ∀ w : List (Slot p), w≠[] →
  |scaled n ((Real.sqrt n)⁻¹*x) (remainderLog P (clippedLaw P τ)) w| ≤
     2^(grade degree w)

theorem log_budget_model (P : RowLaw p) (std : standardRows P) (s n : ℕ) {q τ M x : ℝ}
    (lo : (s+1:ℕ)≤q) (hi : q≤(s+2:ℕ)) (ht : 1≤τ) (hM : 0≤M) (hx : 0≤x)
    (mom : momentBound P q M) (hs : 1≤s) (v1 : (n:ℝ)*τ^(-q)≤1)
    (u1 : (32*(1+M))*(τ*((Real.sqrt n)⁻¹*x))≤1)
    (regime : (n:ℝ)≤τ^3 ∨ (s=2 ∧ ∀i j k,
       (∫y : Vec p,y i*y j*y k ∂(P : Measure _))=0)) : logBudget P τ x n := by
  intro w wne
  let d:=grade degree w
  let u:=(32*(1+M))*(τ*((Real.sqrt n)⁻¹*x))
  have up : 0≤u := by dsimp [u];positivity
  have ud : u^d≤1 := pow_le_one₀ up u1
  have zz : 1≤d := le_trans (List.length_pos_iff.mpr wne) (lengthLeDegree w)
  have two : (2:ℝ)≤2^d := by simpa using pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num) zz
  have bh : 0≤(Real.sqrt n)⁻¹*x := by positivity
  let f:=scaled n ((Real.sqrt n)⁻¹*x) (remainderLog P (clippedLaw P τ))
  change |f w|≤2^d
  apply le_trans _ two
  rcases regime with nb | ⟨rfl,third⟩
  · have res:=logResidual P std s n lo hi ht hM bh mom hs nb w
    let g:=scaled n ((Real.sqrt n)⁻¹*x) (genuine P s)
    change |g w|≤u^d ∧ |f w-g w|≤(n:ℝ)*τ^(-q)*u^d at res
    have ap := abs_sub_abs_le_abs_sub (f w) (g w)
    have c:=mul_le_mul_of_nonneg_right v1 (pow_nonneg up d)
    linarith [res.1,res.2]
  · have bh1: (1:ℝ)≤τ^3:=one_le_pow₀ ht
    have res:=(logResidual P std 2 1 (q:=q) lo hi ht hM bh mom hs (by simpa using bh1) w).2
    have z:=genuineCubicZero P (by simpa using lo) mom std third w
    simp only [scaled,Nat.cast_one,one_mul,z,mul_zero,sub_zero] at res
    have eq : |f w|=(n:ℝ)*|((Real.sqrt n)⁻¹*x)^d*remainderLog P (clippedLaw P τ) w| := by
      simp [f,scaled,d,mul_assoc,abs_mul,abs_of_nonneg bh]
    rw [eq]
    have m:=mul_le_mul_of_nonneg_left res (Nat.cast_nonneg n)
    have c:=mul_le_mul_of_nonneg_right v1 (pow_nonneg up d)
    change _ ≤ (n:ℝ)*(τ^(-q)*u^d) at m
    rw [←mul_assoc] at m
    exact (m.trans c).trans (by linarith)


theorem q_weight (P : RowLaw p) (τ x : ℝ) (n m : ℕ) (hx : 0≤x)
    (hb : logBudget P τ x n) (w : List (Slot p)) :
    x^(grade degree w)*|Qm P τ n m w| ≤ exp 1 * 4^(grade degree w) := by
  let d:=grade degree w
  let f:=scaled n ((Real.sqrt n)⁻¹*x) (remainderLog P (clippedLaw P τ))
  have coeff : x^d*|Qm P τ n m w|=|wordExp f m w| := by
    rw [show wordExp f m w=x^d*Qm P τ n m w from scaleWordExp ..,abs_mul,abs_of_nonneg (pow_nonneg hx _)]
  rw [coeff]
  have bound (a : ℕ) : |wordPower f a w|≤2^w.length * (2:ℝ)^d := by
    apply powerBound f (fun b=> (2:ℝ)^(grade degree b)) a w (by simp [grade]) (fun _=>by positivity) hb
    intro y i;rw [←pow_add,gradeCut]
  have cap: (∑a∈Finset.range (m+1),((a.factorial:ℝ)⁻¹))≤exp 1 := by
    simpa [one_div] using Real.sum_le_exp_of_nonneg (by norm_num : 0≤(1:ℝ)) (m+1)
  calc
    _ ≤ ∑a∈Finset.range (m+1), |(a.factorial:ℝ)⁻¹*wordPower f a w| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑a∈Finset.range (m+1), (a.factorial:ℝ)⁻¹ * (2^w.length*2^d) := by
      apply Finset.sum_le_sum
      intro a _;rw [abs_mul,abs_of_nonneg (by positivity : 0≤(a.factorial:ℝ)⁻¹)]
      gcongr;exact bound a
    _ ≤ exp 1*(2^d*2^d) := by
      rw [←Finset.sum_mul]; apply mul_le_mul cap _ (by positivity) (exp_pos 1).le
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (lengthLeDegree w)) (by positivity)
    _ = _ := by norm_num [←mul_pow,d]

end SelfNormalized.RareGaussian
