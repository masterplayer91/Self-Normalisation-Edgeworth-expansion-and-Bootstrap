import Theorem43SingleEven
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

/- A common centered movement multiplies both signs by the same phase.
Keep the unmarked factors in the estimate, even in the high frequency range. -/
theorem even_cap {x y : ℂ} {r:ℝ} (hx:‖x‖ ≤ r) (hy:‖y‖ ≤ r) : ‖even x y‖ ≤ r := by
  rw [even,norm_div,Complex.norm_ofNat]
  linarith [norm_add_le x y]

theorem odd_cap {r K:ℝ} (rn:0≤r) (kn:0≤K) {x y:ℂ} (hx:‖x‖≤r) (hy:‖y‖≤r)
    (ho:‖odd x y‖≤K) (k : ℕ) :
    ‖odd (x^k) (y^k)‖ ≤ k*K*r^(k-1) := by
  induction k with
  | zero => simp [odd]
  | succ k ih =>
    cases k with
    | zero => simpa
    | succ j =>
      let m:=j+1
      have ex := even_cap (norm_pow x m |>.le.trans (pow_le_pow_left₀ (norm_nonneg _) hx m))
        (norm_pow y m |>.le.trans (pow_le_pow_left₀ (norm_nonneg _) hy m))
      change ‖odd (x^(m+1)) (y^(m+1))‖ ≤ ((m+1:ℕ):ℝ)*K*r^m
      rw [show odd (x^(m+1)) (y^(m+1)) =
         odd (x^m) (y^m)*even x y + even (x^m) (y^m)*odd x y by unfold even odd; ring]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,norm_mul]
      refine (add_le_add (mul_le_mul ih (even_cap hx hy) (norm_nonneg _) (by positivity))
        (mul_le_mul ex ho (norm_nonneg _) (by positivity))).trans_eq ?_
      simp only [m,Nat.succ_sub_one,Nat.cast_succ,pow_succ];ring

theorem odd_mix {r K:ℝ} (rn:0≤r) (kn:0≤K) {x y u v:ℂ} (hx:‖x‖≤r) (hy:‖y‖≤r)
    (hu:‖u‖≤r) (hv:‖v‖≤r) (ho:‖odd x y‖≤K) (hp:‖odd u v‖≤K) (j l:ℕ) :
    ‖odd (x^j*u^l) (y^j*v^l)‖ ≤ ((j+l:ℕ):ℝ)*K*r^(j+l-1) := by
  cases j with
  | zero => simpa using odd_cap rn kn hu hv hp l
  | succ j =>
    cases l with
    | zero => simpa using odd_cap rn kn hx hy ho (j+1)
    | succ l =>
      let m:=j+1
      let h:=l+1
      have ef {x y:ℂ} (a:‖x‖≤r) (b:‖y‖≤r) (t:ℕ) : ‖even (x^t) (y^t)‖ ≤ r^t :=
        even_cap ((norm_pow x t).le.trans (pow_le_pow_left₀ (norm_nonneg _) a t))
          ((norm_pow y t).le.trans (pow_le_pow_left₀ (norm_nonneg _) b t))
      rw [show odd (x^m*u^h) (y^m*v^h) =
        odd (x^m) (y^m)*even (u^h) (v^h) + even (x^m) (y^m)*odd (u^h) (v^h) by
          unfold even odd; ring]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,norm_mul]
      refine (add_le_add (mul_le_mul (odd_cap rn kn hx hy ho m) (ef hu hv h) (norm_nonneg _)
        (by positivity)) (mul_le_mul (ef hx hy m) (odd_cap rn kn hu hv hp h) (norm_nonneg _)
        (by positivity))).trans_eq ?_
      rw [show j.succ+l.succ-1=j+l+1 by omega];simp only [m,h,Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,pow_add,pow_one];ring



/-- A telescoping comparison with one marked row. The even error pays
one row, while the odd error must be matched to a second odd factor. -/
theorem power_discrepancy {r A B C:ℝ} (rn:0≤r) (ru:r≤1)
    (an:0≤A) (bn:0≤B) (cn:0≤C)
    {x y u v:ℂ} (hx:‖x‖≤r) (hy:‖y‖≤r) (hu:‖u‖≤r) (hv:‖v‖≤r)
    (he:‖even (x-u) (y-v)‖≤A) (ho:‖odd (x-u) (y-v)‖≤B)
    (hp:‖odd u v‖≤C) (n:ℕ) :
    ‖even (x^n) (y^n) - even (u^n) (v^n)‖ ≤
      n*(A+B*(n*(B+C)))*r^(n-2) := by
  let f:=fun j:ℕ=>even (x^j*u^(n-j)) (y^j*v^(n-j))
  have eq:even (x^n) (y^n) - even (u^n) (v^n)=∑j ∈ range n,(f (j+1)-f j):=by
    rw [sum_range_sub];simp [f]
  have hm:‖odd x y‖≤B+C:=by
    rw [show odd x y=odd (x-u) (y-v)+odd u v by unfold odd;ring]
    exact (norm_add_le ..).trans (add_le_add ho hp)
  rw [eq]
  refine (norm_sum_le ..).trans (le_trans (sum_le_sum (g:=fun _=> (A+B*(n*(B+C)))*r^(n-2)) ?_) ?_)
  · intro j hj
    have hl:=mem_range.mp hj
    let l:=n-(j+1)
    have h1:j+l=n-1:=by unfold l;omega
    have h2:n-j=l+1:=by unfold l;omega
    let X:=x^j*u^l
    let Y:=y^j*v^l
    have hk {x u:ℂ} (h:‖x‖≤r) (h':‖u‖≤r) : ‖x^j*u^l‖≤r^(n-2) := by
      rw [norm_mul,norm_pow,norm_pow]
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h j)
        (pow_le_pow_left₀ (norm_nonneg _) h' l) (by positivity) (by positivity)).trans ?_
      rw [←pow_add,h1]
      exact pow_le_pow_of_le_one rn ru (by omega)
    have e:‖even X Y‖≤r^(n-2):=even_cap (hk hx hu) (hk hy hv)
    have o:‖odd X Y‖≤n*(B+C)*r^(n-2):=by
      refine (odd_mix rn (add_nonneg bn cn) hx hy hu hv hm (hp.trans
        (le_add_of_nonneg_left bn)) j l).trans ?_
      rw [h1,show n-1-1=n-2 by omega]
      gcongr;omega
    have ht:f (j+1)-f j = even (x-u) (y-v)*even X Y + odd (x-u) (y-v)*odd X Y:=by
      dsimp only [f,X,Y]
      rw [h2,show n-(j+1)=l from rfl]
      unfold even odd;ring
    rw [ht]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul he e (norm_nonneg _) an)
      (mul_le_mul ho o (norm_nonneg _) bn)).trans_eq (by ring)
  · simp [mul_assoc]

end OrdinaryWildThreeHalves.EvenFit.Motion
