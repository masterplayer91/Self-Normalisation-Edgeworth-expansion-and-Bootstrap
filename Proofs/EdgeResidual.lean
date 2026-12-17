import Outer
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments Real
open scoped BigOperators

theorem genuineSupport {p} (P:RowLaw p) (s k:ℕ) (w:List (Slot p))
    (small:grade degree w<3*k):wordPower (genuine P s) k w=0:=by
  induction k generalizing w with
  | zero=>omega
  | succ k h=>
    rw [wordPower];apply Finset.sum_eq_zero;intro i _
    by_cases three:3≤grade degree (w.take i)
    · have h1:=gradeCut w i;rw [h _ (by omega),mul_zero]
    · simp [genuine,three]

theorem physicalScaling {n h x:ℝ} (nh:n*h^2=1) (j k d:ℕ) (dg:d=j+2*k):
    n^k*(h*x)^d=h^j*x^d:=by
  have a:n^k*h^(2*k)=1:=by
    simpa only [mul_pow,←pow_mul,one_pow] using congrArg (fun z:ℝ=>z^k) nh
  have e:n^k*h^d=h^j:=by rw [dg,pow_add,mul_left_comm,a,mul_one]
  rw [mul_pow h x,←mul_assoc,e]

/-- The genuine part at a retained excess j, with the geometric cap in
the full exponential, is exactly the j-th coefficient in the manuscript. -/
theorem retainedEdgeEquality {p} (P:RowLaw p) (s j m:ℕ) (jm:j≤m) (w:List (Slot p))
    {n h x:ℝ} (nh:n*h^2=1):
    h^j*x^(grade degree w)*wordCoefficient (edgeJet P s j) w=
      ∑k∈Finset.range (m+1),
        if grade degree w=j+2*k then (k.factorial:ℝ)⁻¹*wordPower (scaled n (h*x) (genuine P s)) k w else 0:=by
  rw [edgeJetWord,Finset.mul_sum]
  let A:=fun k:ℕ=>if grade degree w=j+2*k then (k.factorial:ℝ)⁻¹*
    wordPower (scaled n (h*x) (genuine P s)) k w else 0
  calc
    _=∑k∈Finset.range (j+1),A k:=by
      apply Finset.sum_congr rfl;intro k _
      dsimp only [A]
      by_cases d:grade degree w=j+2*k
      · rw [if_pos d,if_pos d,powerScaled,physicalScaling nh j k _ d];ring
      · simp [d]
    _=∑k∈Finset.range (m+1),A k:=by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k _ hj;have K:=Finset.mem_range.not.mp hj
      dsimp [A]
      split
      · rename_i d
        rw [powerScaled,genuineSupport P s k w (by omega),mul_zero,mul_zero]
      · rfl

/-- All k-fold products of the true logarithmic factors have a parameter-
uniform bound even outside the retained range, provided grade is tracked. -/
theorem genuinePowerBound {p} (P:RowLaw p) (s k:ℕ) {q M:ℝ}
    (q0:0≤q) (low:(s+1:ℕ)≤q) (m0:0≤M) (mom:momentBound P q M) (w:List (Slot p)):
    |wordPower (genuine P s) k w|≤2^w.length*(32*(1+M))^(grade degree w):=by
  let B:=32*(1+M)
  let E:=fun z:List (Slot p)=>B^(grade degree z)
  have B0:0≤B:=by dsimp [B];linarith
  apply powerBound _ E k w (by simp [E,grade]) (fun _=>pow_nonneg B0 _)
  · intro z _
    dsimp only [genuine]
    split
    · rename_i inside
      have r:=(actualLogComparison P z (τ:=1) q0 le_rfl m0 mom).1 ((Nat.cast_le.mpr inside.2).trans low)
      apply r.1.trans
      let d:=grade degree z
      have dn:(d:ℝ)≤2^d:=by exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le
      have ln:(2:ℝ)^z.length≤2^d:=pow_le_pow_right₀ (by norm_num) (lengthLeDegree z)
      have b:=mul_le_mul dn ln (by positivity) (by positivity)
      have cb:0≤(4*(1+M))^d:=by positivity
      have one:=mul_le_mul_of_nonneg_right b cb
      change (d:ℝ)*2^z.length*(4*(1+M))^d≤B^d
      apply one.trans
      rw [←mul_pow,←mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      dsimp only [B];nlinarith
    · exact (abs_zero : |(0:ℝ)|=0).le.trans (pow_nonneg B0 _)
  · intro z i;dsimp [E];rw [←pow_add,gradeCut]

/-- Bound for one genuine summand left after rectangle derivative weights
are incorporated. j = d - 2 k is the classical Edgeworth index. -/
theorem omittedGenuineTerm {p} (P:RowLaw p) (s k j:ℕ) {q M n h x:ℝ}
    (q0:0≤q) (low:(s+1:ℕ)≤q) (m0:0≤M) (mom:momentBound P q M)
    (h0:0≤h) (x1:1≤x) (nh:n*h^2=1) (w:List (Slot p)) (wg:grade degree w=j+2*k):
    |(k.factorial:ℝ)⁻¹*wordPower (scaled n (h*x) (genuine P s)) k w|≤
      2^w.length*(32*(1+M))^(grade degree w)*(h*x^3)^j:=by
  let d:=grade degree w
  have x0:0≤x:=by linarith
  have inv0:0≤(k.factorial:ℝ)⁻¹:=by positivity
  have f1:1≤(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have inv1: (k.factorial:ℝ)⁻¹≤1:=inv_le_one_of_one_le₀ f1
  by_cases dk:d<3*k
  · rw [powerScaled,genuineSupport P s k w dk,mul_zero,mul_zero,abs_zero]
    positivity
  · rw [powerScaled,physicalScaling nh j k _ wg,abs_mul,abs_mul,abs_of_nonneg inv0,
      abs_of_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg x0 _))]
    have dd:d≤3*j:=by change d=j+2*k at wg;omega
    have px:=pow_le_pow_right₀ x1 dd
    have ca:=genuinePowerBound P s k q0 low m0 mom w
    have b:=mul_le_mul (mul_le_mul_of_nonneg_left px (pow_nonneg h0 j)) ca (abs_nonneg _) (mul_nonneg (pow_nonneg h0 j) (pow_nonneg x0 (3*j)))
    exact (mul_le_mul inv1 b (by positivity) zero_le_one).trans_eq (by rw [one_mul,mul_pow h (x^3),←pow_mul];ring)


/-- Exact algebraic remainder before testing against the Gaussian
derivatives. All retained weights are the literal manuscript coefficients. -/
theorem genuineRemainder {p} (P:RowLaw p) (s m:ℕ) (sm:s≤m+1) (w:List (Slot p))
    {n h x:ℝ} (nh:n*h^2=1):
    wordExp (scaled n (h*x) (genuine P s)) m w-
      ∑j∈Finset.range s,h^j*x^(grade degree w)*wordCoefficient (edgeJet P s j) w=
      ∑k∈Finset.range (m+1),if s≤grade degree w-2*k then
        (k.factorial:ℝ)⁻¹*wordPower (scaled n (h*x) (genuine P s)) k w else 0:=by
  classical
  let d:=grade degree w
  let A:=fun k:ℕ=>(k.factorial:ℝ)⁻¹*wordPower (scaled n (h*x) (genuine P s)) k w
  have e:∑j∈Finset.range s,h^j*x^d*wordCoefficient (edgeJet P s j) w=
     ∑j∈Finset.range s,∑k∈Finset.range (m+1), if d=j+2*k then A k else 0:=by
    apply Finset.sum_congr rfl;intro j hj
    have jj:=Finset.mem_range.mp hj
    exact retainedEdgeEquality P s j m (by omega) w nh
  unfold wordExp
  change (∑k∈Finset.range (m+1),A k)-(∑j∈Finset.range s,h^j*x^d*wordCoefficient (edgeJet P s j) w)=_
  rw [e,Finset.sum_comm,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro k _
  by_cases kd:2*k≤d
  · have c (j:ℕ):(d=j+2*k)↔(j=d-2*k):=by omega
    simp_rw [c]
    rw [Finset.sum_ite_eq']
    by_cases df:d-2*k<s
    · simp [Finset.mem_range,df,not_le.mpr df,d]
    · simp [Finset.mem_range,df,le_of_not_gt df,d,A]
  · have zero:A k=0:=by
      dsimp [A];rw [powerScaled,genuineSupport P s k w (by change d<3*k;omega),mul_zero,mul_zero]
    change A k-(∑j∈Finset.range s,if d=j+2*k then A k else 0)=(if s≤d-2*k then A k else 0)
    simp [zero]

/-- Full per-word population comparison with the actual Edgeworth
coefficients and derivative scale x. The sum over k retains j=d−2k and
the support 3k≤d, so its subsequent derivative cost has d≤3j. -/
theorem physicalWordRemainder {p} (P:RowLaw p) (std:standardRows P) (s n m:ℕ) {q τ M h x:ℝ}
    (lo:(s+1:ℕ)≤q) (hi:q≤(s+2:ℕ)) (ht:1≤τ) (hM:0≤M) (hp:0≤h) (hx:1≤x) (mom:momentBound P q M)
    (ss:1≤s) (sm:s≤m+1) (nh:(n:ℝ)*h^2=1) (nBound:(n:ℝ)≤τ^3) (small:(n:ℝ)*τ^(-q)≤1)
    (w:List (Slot p)):
    let d:=grade degree w
    let C:=32*(1+M)
    let v:=(n:ℝ)*τ^(-q)
    let u:=τ*(h*x)
    |wordExp (scaled n (h*x) (remainderLog P (clippedLaw P τ))) m w-
       ∑j∈Finset.range s,h^j*x^d*wordCoefficient (edgeJet P s j) w|≤
     exp 1*2^w.length*w.length*v*(2*(C*u))^d+
     ∑k∈Finset.range (m+1), if 3*k≤d ∧ s≤d-2*k then
       2^w.length*C^d*(h*x^3)^(d-2*k) else 0:=by
  intro d C v u
  let F:=wordExp (scaled n (h*x) (remainderLog P (clippedLaw P τ))) m w
  let G:=wordExp (scaled n (h*x) (genuine P s)) m w
  let Z:=∑j∈Finset.range s,h^j*x^d*wordCoefficient (edgeJet P s j) w
  have h0:0≤h*x:=mul_nonneg hp (by linarith)
  have err:=actualOuterDifference P std s n m lo hi ht hM h0 mom ss nBound small w
  have e:G-Z=∑k∈Finset.range (m+1),if s≤d-2*k then (k.factorial:ℝ)⁻¹*
      wordPower (scaled n (h*x) (genuine P s)) k w else 0:=genuineRemainder P s m sm w nh
  change |F-Z|≤_
  rw [show F-Z=(F-G)+(G-Z) by ring];apply (abs_add_le _ _).trans
  apply add_le_add err
  rw [e];apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum;intro k _
  by_cases kd:3*k≤d
  · by_cases ks:s≤d-2*k
    · rw [if_pos ks,if_pos ⟨kd,ks⟩]
      have q0:0≤q:=(Nat.cast_nonneg _).trans lo
      exact omittedGenuineTerm P s k (d-2*k) q0 lo hM mom hp hx nh w (by change d=d-2*k+2*k;omega)
    · simp [ks]
  · simp [kd,powerScaled,genuineSupport P s k w (show grade degree w<3*k from lt_of_not_ge kd)]

end SelfNormalized.RowCoefficient
