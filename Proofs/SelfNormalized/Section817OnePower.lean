import SelfNormalized.Section817MotionCF
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

/-- A one-sided transform must keep a linear term. This is the exact
first differential of the iid product with its unmarked rows retained. -/
theorem first_power {x u:ℂ} {r B:ℝ} (rn:0≤r) (bn:0≤B)
    (hx:‖x‖≤r) (hu:‖u‖≤r) (hb:‖x-u‖≤B) (j:ℕ):
    ‖x^j-u^j‖≤j*B*r^(j-1):=by
  have eq (a b:ℂ):‖odd a b‖=‖a-b‖/2:=by rw [odd,norm_div,Complex.norm_ofNat]
  have l:‖odd x u‖≤B/2:=by rw [eq];gcongr
  have s:=odd_cap rn (div_nonneg bn (by norm_num : (0:ℝ)≤2)) hx hu l j
  rw [eq] at s
  linarith

theorem linear_power {x u w:ℂ} {r A B:ℝ}
    (rn:0≤r) (ru:r≤1) (an:0≤A) (bn:0≤B)
    (hx:‖x‖≤r) (hu:‖u‖≤r) (ha:‖x-u-w‖≤A) (hb:‖x-u‖≤B) (n:ℕ):
    ‖x^n-u^n-n*w*u^(n-1)‖≤n*(A+B*(n*B))*r^(n-2) := by
  let f:=fun j:ℕ=>x^j*u^(n-j)-j*w*u^(n-1)
  have eq:x^n-u^n-n*w*u^(n-1)=∑j ∈ range n,(f (j+1)-f j):=by
    rw [sum_range_sub];simp [f];ring
  rw [eq]
  refine (norm_sum_le ..).trans (le_trans (sum_le_sum (g:=fun _=> (A+B*(n*B))*r^(n-2)) ?_) ?_)
  · intro j hj
    have hl:=mem_range.mp hj
    let l:=n-(j+1)
    have h1:j+l=n-1:=by unfold l;omega
    have h2:n-j=l+1:=by unfold l;omega
    have h3:n-2≤j-1+l:=by omega
    have t:‖(x^j-u^j)*u^l‖≤n*B*r^(n-2):=by
      rw [norm_mul,norm_pow]
      refine (mul_le_mul (first_power rn bn hx hu hb j)
        (pow_le_pow_left₀ (norm_nonneg _) hu l) (by positivity) (by positivity)).trans ?_
      rw [mul_assoc,←pow_add]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hl.le) bn)
        (pow_le_pow_of_le_one rn ru h3) (by positivity) (by positivity)
    have e:‖u^(n-1)‖≤r^(n-2):=by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hu _).trans (pow_le_pow_of_le_one rn ru (by omega))
    have ht:f (j+1)-f j = (x-u-w)*u^(n-1) + (x-u)*((x^j-u^j)*u^l):=by
      unfold f
      rw [h2,show n-(j+1)=l from rfl,←h1,Nat.cast_add,Nat.cast_one,pow_add u j l]
      ring
    rw [ht]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul ha e (norm_nonneg _) an)
      (mul_le_mul hb t (norm_nonneg _) bn)).trans_eq (by ring)
  · simp [mul_assoc]

theorem raw_errors {z d:ℂ} (hz:z.re=0) (hd:d.re=0):
    ‖plus z d-1-z‖ ≤ C*radius z d^2 ∧ ‖plus z d-1‖ ≤ C*radius z d := by
  let r:=radius z d
  have rn:=rnon z d
  have zr:‖z‖≤r:=le_add_of_nonneg_right (sqrt_nonneg _)
  have sr:√‖d‖≤r:=le_add_of_nonneg_left (norm_nonneg _)
  have dd:‖d‖≤r^2:=(sq_sqrt (norm_nonneg _)).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) sr 2)
  have c6:6≤C:=by
    unfold C tangentTaylorConstant; linarith [exp_pos 1,exp_pos 0, mul_pos
      (show 0<4+exp 1 by positivity) (exp_pos 1)]
  have e:‖plus z d-1‖≤2:=by
    have h:=(norm_sub_le (plus z d) 1).trans (add_le_add (waves hz hd).1 norm_one.le)
    linarith
  by_cases h:r≤1
  · have a:=small_exp z hz
    have b:=small_exp (-d) (by simp [hd])
    rw [norm_neg] at b
    have e0:‖plus z d-1-z‖ ≤ 5*r^2:=by
      rw [show plus z d-1-z=Complex.exp z*(Complex.exp (-d)-1)+(Complex.exp z-1-z) by
        rw [plus,sub_eq_add_neg z,Complex.exp_add];ring]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,Complex.norm_exp,hz,exp_zero,one_mul]
      linarith only [b.1,a.2,dd,pow_le_pow_left₀ (norm_nonneg _) zr 2]
    refine ⟨e0.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)),?_⟩
    have u:‖plus z d-1‖≤‖plus z d-1-z‖+‖z‖:=by rw [add_comm];exact norm_le_insert' _ _
    change ‖plus z d-1‖ ≤ C*r
    change 0≤r at rn
    nlinarith only [e0,h,rn,c6,u,zr]
  · have l:1≤r:=le_of_not_ge h
    change ‖plus z d-1-z‖ ≤ C*r^2 ∧ ‖plus z d-1‖ ≤ C*r
    constructor
    · refine (norm_sub_le ..).trans ?_
      nlinarith only [zr,e,l,mul_le_mul_of_nonneg_right c6 (sq_nonneg r)]
    · nlinarith only [e,l,c6]


theorem signed_power {x u w:ℂ} {r A B:ℝ}
    (rn:0≤r) (ru:r≤1) (an:0≤A) (bn:0≤B)
    (hx:‖x‖≤r) (hu:‖u‖≤r) (ha:‖x-u-w‖≤A) (hb:‖w‖≤B) (n:ℕ):
    ‖x^n-u^n-n*w*u^(n-1)‖≤3*(n*(A+B*(n*B)))*r^(n-2) := by
  by_cases h:n*A≤1
  · have m:‖x-u‖≤A+B:=by
      apply le_trans (norm_le_insert' (x-u) w)
      rw [add_comm];exact add_le_add ha hb
    refine (linear_power rn ru an (add_nonneg an bn) hx hu ha m n).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left h (by positivity:0≤n*A),sq_nonneg (n*A-n*B),
      sq_nonneg (n*B)]
  · have l:1≤n*A:=le_of_not_ge h
    have p {y:ℂ} (hy:‖y‖≤r) (k:ℕ) (hk:n-2≤k):‖y^k‖≤r^(n-2):=by
      rw [norm_pow];exact (pow_le_pow_left₀ (norm_nonneg _) hy k).trans
        (pow_le_pow_of_le_one rn ru hk)
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    have m:2+n*B≤3*(n*(A+B*(n*B))):=by nlinarith only [l,sq_nonneg (n*B-1),sq_nonneg (n*B)]
    refine (add_le_add ((norm_sub_le ..).trans (add_le_add (p hx n (by omega)) (p hu n (by omega))))
      (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) (p hu (n-1) (by omega))
        (norm_nonneg _) (by positivity))).trans ?_
    exact (show _=(2+n*B)*r^(n-2) by ring).le.trans (mul_le_mul_of_nonneg_right m (by positivity))

end OrdinaryWildThreeHalves.EvenFit.Motion
