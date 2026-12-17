import BlockPath
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix ContDiff
open Set (Icc)
variable {p s r n : ℕ} {K : ℝ}

/-- The normalizing product, kept independent of the sample size. -/
def pref (r : ℕ) (t : ℝ) : ℝ := (∏ j ∈ range r, (1-(j:ℝ)*t^2)) / (r.factorial:ℝ)

theorem pref_step (hr : r ≤ n) (np : 0 < n) :
    pref r (stepSize n) = (n.choose r:ℝ) * stepSize n^(2*r) := by
  have np' : 0 < (n:ℝ) := by exact_mod_cast np
  have e (j : ℕ) (hj : j ∈ range r) :
      1-(j:ℝ)*stepSize n ^ 2 = ((n-j:ℕ):ℝ)*stepSize n ^ 2 := by
    have jn := (mem_range.mp hj).le.trans hr
    rw [Nat.cast_sub jn, sub_mul]
    congr 1
    rw [stepSize,inv_pow,sq_sqrt np'.le,mul_inv_cancel₀ np'.ne']
  unfold pref
  rw [prod_congr rfl e,prod_mul_distrib,prod_const,card_range,
    ← Nat.cast_prod,← Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,← pow_mul]
  have d : 0 < (r.factorial:ℝ) := by positivity
  field_simp
  ring

theorem pref_bound (hr : r ≤ n) (np : 0 < n) : |pref r (stepSize n)| ≤ 1 := by
  rw [pref_step hr np,abs_of_nonneg (by unfold stepSize; positivity)]
  have le : (n.choose r:ℝ) ≤ (n:ℝ)^r := by exact_mod_cast Nat.choose_le_pow n r
  exact (mul_le_mul_of_nonneg_right le (by unfold stepSize; positivity)).trans_eq (h_pair np r)

theorem pref_smooth (r : ℕ) : ContDiff ℝ ∞ (pref r) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => ∏ j ∈ range r, (1-(j:ℝ)*t^2)) := by
    induction r with
    | zero => simpa using (contDiff_const (𝕜:=ℝ) (n:=∞) (c:=(1:ℝ)) (E:=ℝ))
    | succ r ih =>
      simp only [prod_range_succ]
      exact ih.mul (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  exact h.div_const _

theorem inf_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (deriv f) x :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem inf_iter {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv k f) x := by
  induction k with
  | zero => simpa
  | succ k ih => rw [iteratedDeriv_succ]; exact inf_deriv ih

theorem inf_jet {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((inf_iter hf k).differentiableAt (by simp)).hasDerivAt

theorem nat_le_inf (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤)

/-- Recursion for Leibniz differentiation. -/
theorem jet_mul {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (k : ℕ) :
    iteratedDeriv (k+1) (fun t => f t * g t) x =
      iteratedDeriv k (fun t => deriv f t * g t) x +
      iteratedDeriv k (fun t => f t * deriv g t) x := by
  have e : deriv (fun t => f t * g t) =ᶠ[𝓝 x]
      ((fun t => deriv f t * g t) + (fun t => f t * deriv g t)) := by
    have a : ContDiffAt ℝ 1 f x := hf.of_le (by simp)
    have b : ContDiffAt ℝ 1 g x := hg.of_le (by simp)
    filter_upwards [a.eventually (by simp),b.eventually (by simp)] with t ht ht'
    exact deriv_mul (ht.differentiableAt le_rfl) (ht'.differentiableAt le_rfl)
  rw [iteratedDeriv_succ',e.iteratedDeriv_eq k,
    iteratedDeriv_add (((inf_deriv hf).mul hg).of_le (nat_le_inf k))
      ((hf.mul (inf_deriv hg)).of_le (nat_le_inf k))]

theorem jet_mul_bound {f g : ℝ → ℝ} {x V A B : ℝ} (v : 1 ≤ V) (k : ℕ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (a : ∀ j ≤ k, |iteratedDeriv j f x| ≤ A)
    (b : ∀ j ≤ k, |iteratedDeriv j g x| ≤ B * V ^ j) :
    |iteratedDeriv k (fun t => f t * g t) x| ≤ 2^k * A * B * V^k := by
  have vp : 0 < V := zero_lt_one.trans_le v
  have a0 : 0 ≤ A := (abs_nonneg _).trans (a 0 (Nat.zero_le _))
  have b0 : 0 ≤ B := by simpa using (abs_nonneg _).trans (b 0 (Nat.zero_le _))
  induction k generalizing f g B with
  | zero =>
    simpa [abs_mul] using mul_le_mul (a 0 le_rfl) (b 0 le_rfl) (abs_nonneg _) a0
  | succ k ih =>
    rw [jet_mul hf hg]
    have a' (j : ℕ) (h : j ≤ k) : |iteratedDeriv j (deriv f) x| ≤ A := by
      rw [← iteratedDeriv_succ']; exact a _ (by omega)
    have b' (j : ℕ) (h : j ≤ k) : |iteratedDeriv j (deriv g) x| ≤ B * V * V^j := by
      rw [← iteratedDeriv_succ',mul_assoc,← pow_succ']; exact b _ (by omega)
    have fst := ih (inf_deriv hf) hg a' (fun j h => b j (by omega)) b0
    have snd := ih hf (inf_deriv hg) (fun j h => a j (by omega)) b' (by positivity)
    apply (abs_add_le ..).trans
    apply (add_le_add fst snd).trans
    have y : 0 ≤ 2^k * A * B * V^k := by positivity
    rw [pow_succ,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left v y]

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.jet_mul_bound
