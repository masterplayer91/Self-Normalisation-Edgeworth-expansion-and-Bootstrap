import EdgeResidual
noncomputable section
namespace SelfNormalized.RowCoefficient
open Real Specification Experiments
open scoped BigOperators

/-- A derivative packet containing every coordinate labelling of one fixed
slot pattern. Consequently the maximum coefficient is taken before summing
absolute Gaussian derivatives. -/
theorem patternContraction {p} (P:RowLaw p) (std:standardRows P) (s n m d r:ℕ)
    {q τ M h x J:ℝ} (lo:(s+1:ℕ)≤q) (hi:q≤(s+2:ℕ)) (ht:1≤τ) (hM:0≤M)
    (hp:0≤h) (hx:1≤x) (mom:momentBound P q M)
    (ss:1≤s) (sm:s≤m+1) (nh:(n:ℝ)*h^2=1) (nBound:(n:ℝ)≤τ^3) (small:(n:ℝ)*τ^(-q)≤1)
    (words:(Fin r→Fin p)→List (Slot p)) (len:∀z,(words z).length=r)
    (weight:∀z,grade degree (words z)=d) (der:(Fin r→Fin p)→ℝ) (jac:∑z,|der z|≤J):
    let C:=32*(1+M)
    let v:=(n:ℝ)*τ^(-q)
    let u:=τ*(h*x)
    |∑z, der z*(wordExp (scaled n (h*x) (remainderLog P (clippedLaw P τ))) m (words z)-
       ∑j∈Finset.range s,h^j*x^d*wordCoefficient (edgeJet P s j) (words z))|≤
     J*(exp 1*2^r*r*v*(2*(C*u))^d+
     ∑k∈Finset.range (m+1), if 3*k≤d ∧ s≤d-2*k then
       2^r*C^d*(h*x^3)^(d-2*k) else 0):=by
  intro C v u
  let U:=exp 1*2^r*r*v*(2*(C*u))^d+
     ∑k∈Finset.range (m+1), if 3*k≤d ∧ s≤d-2*k then
       2^r*C^d*(h*x^3)^(d-2*k) else 0
  have c0:0≤C:=by dsimp [C];positivity
  have v0:0≤v:=by dsimp [v];exact mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (by linarith) _)
  have u0:0≤u:=by dsimp [u];positivity
  have un:0≤U:=by dsimp [U];apply add_nonneg (by positivity);apply Finset.sum_nonneg;intro k _;split <;> positivity
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul]
  have h (z:Fin r→Fin p):=
    physicalWordRemainder P std s n m lo hi ht hM hp hx mom ss sm nh nBound small (words z)
  have b:=Finset.sum_le_sum (s:=Finset.univ) fun z _=>mul_le_mul_of_nonneg_left (h z) (abs_nonneg (der z))
  simp only [len,weight] at b
  apply b.trans
  change ∑z, |der z| * U≤J*U
  rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right jac un

/-- Summability of the full error contribution after inserting the Gaussian
derivative majorant and counting all patterns. -/
theorem cutoffSummability (m:ℕ) {A u v:ℝ} (a0:0≤A) (u0:0≤u) (v0:0≤v)
    (small:A*m*u≤1/2):
    (∑d∈Finset.range m,v*(A*(d+1:ℕ)*u)^(d+1))≤v:=by
  have b:∑d∈Finset.range m,(A*(d+1:ℕ)*u)^(d+1)≤∑d∈Finset.range m,(1/2:ℝ)^(d+1):=by
    apply Finset.sum_le_sum;intro d hd
    have lt:=Finset.mem_range.mp hd
    apply pow_le_pow_left₀ (by positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast (show d+1≤m by omega)) a0) u0).trans small
  have G:(∑d∈Finset.range m,(1/2:ℝ)^(d+1))≤1:=by
    simp_rw [pow_succ];rw [←Finset.sum_mul]
    have h:=(summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).sum_le_tsum
      (Finset.range m) (fun i _=>by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)] at h
    norm_num at h;linarith
  rw [←Finset.mul_sum];simpa using mul_le_mul_of_nonneg_left (b.trans G) v0

/-- Count all admissible (physical degree, number of genuine factors)
pairs rather than multiplying a geometric bound by the global cutoff m. -/
theorem genuineSummability {s m:ℕ} (ss:0<s) {A w:ℝ} (a1:1≤A) (w0:0≤w)
    (ratio:exp 3*((6*A)*m)^3*w≤1/2):
    ∑d∈Finset.range (m+1),∑k∈Finset.range (m+1),
      (if 3*k≤d ∧ s≤d-2*k then (A*d)^d*w^(d-2*k) else 0)≤
       2*((6*A*s)^(3*s)*w^s):=by
  classical
  let U:=fun d k:ℕ=>if 3*k≤d ∧ s≤d-2*k then (A*d)^d*w^(d-2*k) else 0
  let M:=fun j:ℕ=>(3*A*j)^(3*j)*w^j
  have a0:0≤A:=by linarith
  have b0 (j):0≤M j:=by dsimp [M];positivity
  have bd (d k:ℕ) (dd:d≤m) (kk:k≤m):U d k≤
      ∑v∈Finset.range (m+1-s),if k≤s+v ∧ d=(s+v)+2*k then M (s+v) else 0:=by
    dsimp only [U]
    split
    · rename_i ok
      let v:=d-2*k-s
      have bv:v<m+1-s:=by dsimp [v];omega
      have ex:d=(s+v)+2*k:=by dsimp [v];omega
      have k0:k≤s+v:=by omega
      have dg:d≤3*(s+v):=by omega
      have jj:1≤(s+v:ℕ):=by omega
      have one:1≤3*A*(s+v:ℕ):=by
        have c:(1:ℝ)≤(s+v:ℕ):=by exact_mod_cast jj
        nlinarith [mul_le_mul_of_nonneg_left c a0]
      have ad:A*d≤3*A*(s+v:ℕ):=by
        have le:(d:ℝ)≤3*(s+v:ℕ):=by exact_mod_cast dg
        exact (mul_le_mul_of_nonneg_left le a0).trans_eq (by ring)
      have powb:=(pow_le_pow_left₀ (mul_nonneg a0 (Nat.cast_nonneg _)) ad d).trans (pow_le_pow_right₀ one dg)
      have jEq:d-2*k=s+v:=by omega
      rw [jEq]
      apply (mul_le_mul_of_nonneg_right powb (pow_nonneg w0 _)).trans
      have nonneg (j:ℕ) (_:j∈Finset.range (m+1-s)):0≤(if k≤s+j∧d=(s+j)+2*k then M (s+j) else 0):=by split <;> simp [b0]
      have good:k≤s+v∧d=s+v+2*k:=⟨k0,ex⟩
      simpa only [if_pos good,M] using Finset.single_le_sum nonneg (Finset.mem_range.mpr bv)
    · apply Finset.sum_nonneg;intro j _;split <;> simp [b0]
  apply (Finset.sum_le_sum (fun d hd=>Finset.sum_le_sum (fun k hk=>bd d k
    (by have h:=Finset.mem_range.mp hd;omega) (by have h:=Finset.mem_range.mp hk;omega)))).trans
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s:=Finset.range (m+1)) (t:=Finset.range (m+1-s))]
  rw [Finset.sum_comm]
  apply le_trans _ (CoefficientTail.genuine_sum ss (show 0≤6*A by linarith) w0 ratio)
  rw [Finset.sum_comm (s:=Finset.range (m+1)) (t:=Finset.range (m+1-s))]
  apply Finset.sum_le_sum;intro t _
  let j:=s+t
  have all (k:ℕ): (∑d∈Finset.range (m+1),if k≤j∧d=j+2*k then M j else 0)≤
      (if k≤j then M j else 0):=by
    by_cases k0:k≤j
    · simp only [k0,true_and,if_true,Finset.sum_ite_eq']
      split <;> simp [b0]
    · simp [k0]
  have cap:(∑k∈Finset.range (m+1), if k≤j then M j else 0)≤(j+1:ℕ)*M j:=by
    rw [←Finset.sum_filter]
    have le :((Finset.range (m+1)).filter (fun k=>k≤j)).card≤j+1:=by
      apply (Finset.card_le_card (t:=Finset.range (j+1)) _).trans_eq (Finset.card_range _)
      intro a h;exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp h).2)
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (b0 j)
  apply ((Finset.sum_le_sum (fun k _=>all k)).trans cap).trans
  have jj:0<j:=by dsimp [j];omega
  have factor:(↑(j+1):ℝ)≤2^(3*j):=by
    have a:j+1≤2^j:=Nat.lt_two_pow_self
    have l:(2:ℕ)^j≤2^(3*j):=pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast a.trans l
  have bb:=mul_le_mul_of_nonneg_right factor (b0 j)
  apply bb.trans_eq
  change 2^(3*j)*((3*A*j)^(3*j)*w^j)=(6*A*j)^(3*j)*w^j
  rw [←mul_assoc,←mul_pow];congr 2;ring

end SelfNormalized.RowCoefficient
