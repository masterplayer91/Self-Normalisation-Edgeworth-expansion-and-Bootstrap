import Action
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments Real
open scoped BigOperators

def Qm {p} (P:RowLaw p) (τ:ℝ) (n m:ℕ) (w:List (Slot p)):ℝ:=
   wordExp (scaled n (√n)⁻¹ (remainderLog P (clippedLaw P τ))) m w

def testedQm {p} (P:RowLaw p) (τ:ℝ) (n m:ℕ) (A:Fin p→Fin p→ℝ) (B:Set (Vec p)):ℝ:=
  boxAction m (fun w=>Qm P τ n m w*evalWord (gaussianBoundary A B) w 0)

theorem scaleWordExp {p} (f:List (Slot p)→ℝ) (n h x:ℝ) (m:ℕ) (w:List (Slot p)):
    wordExp (scaled n (h*x) f) m w=x^(grade degree w)*wordExp (scaled n h f) m w:=by
  unfold wordExp;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k _
  rw [powerScaled,powerScaled,mul_pow h x];ring

def wordDifference {p} (P:RowLaw p) (τ:ℝ) (n m s:ℕ) (w:List (Slot p)):ℝ:=
  Qm P τ n m w-∑j∈Finset.range s,((√n)⁻¹)^j*wordCoefficient (edgeJet P s j) w

theorem testedDifference {p} (P:RowLaw p) (τ:ℝ) (n m s:ℕ) (A:Fin p→Fin p→ℝ) (B:Set (Vec p))
    (pos:0<s) (cap:3*(s-1)≤m):
    testedQm P τ n m A B-expansion P A B s n=
      boxAction m (fun w=>wordDifference P τ n m s w*evalWord (gaussianBoundary A B) w 0):=by
  rw [←expansionAtWords P A B s n m pos cap];unfold testedQm wordDifference
  simp_rw [sub_mul,sub_eq_add_neg]
  rw [boxActionAdd]
  have negfun {p} (m:ℕ) (f:List (Slot p)→ℝ):boxAction m (fun z=>-f z) = -boxAction m f:=by
    simpa using boxActionSmul m (-1) f
  rw [negfun]

private theorem coefficientPattern {p} (P:RowLaw p) (std:standardRows P) (s n m d r:ℕ)
    {q τ M x Y:ℝ} (lo:(s+1:ℕ)≤q) (hi:q≤(s+2:ℕ)) (ht:1≤τ) (hM:0≤M)
    (hx:1≤x) (mom:momentBound P q M) (ss:1≤s) (sm:s≤m+1) (hn:0<n)
    (nBound:(n:ℝ)≤τ^3) (small:(n:ℝ)*τ^(-q)≤1)
    (pat:Fin r→Bool) (gd:patternGrade pat=d) (der:(Fin r→Fin p)→ℝ) (jac:∑z,|der z|≤Y*x^d):
    let h:=(√n)⁻¹
    let C:=32*(1+M)
    let v:=(n:ℝ)*τ^(-q)
    let u:=τ*(h*x)
    |∑z, wordDifference P τ n m s (List.ofFn (make pat z))*der z|≤
     Y*(exp 1*2^r*r*v*(2*(C*u))^d+
     ∑k∈Finset.range (m+1), if 3*k≤d ∧ s≤d-2*k then
       2^r*C^d*(h*x^3)^(d-2*k) else 0):=by
  intro h C v u
  let words:=fun z:Fin r→Fin p=>List.ofFn (make pat z)
  have deg (z):grade degree (words z)=d:=(makeDegree pat z).trans gd
  have len (z):(words z).length=r:=List.length_ofFn
  have h0:0≤h:=by dsimp [h];positivity
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have nh:(n:ℝ)*h^2=1:=by dsimp [h];rw [inv_pow,sq_sqrt hn'.le,mul_inv_cancel₀ hn'.ne']
  have xp:0<x^d:=pow_pos (by linarith) _
  have jac':∑z,|der z/x^d|≤Y:=by
    simp_rw [abs_div,abs_of_pos xp];rw [←Finset.sum_div];exact (div_le_iff₀ xp).mpr jac
  have big:=patternContraction P std s n m d r lo hi ht hM h0 hx mom ss sm nh nBound small words
    len deg (fun z=>der z/x^d) jac'
  apply le_trans (le_of_eq _) big
  congr 1;apply Finset.sum_congr rfl;intro z _
  rw [scaleWordExp,deg]
  have eq: (∑j∈Finset.range s,h^j*x^d*wordCoefficient (edgeJet P s j) (words z))=
      x^d*(∑j∈Finset.range s,h^j*wordCoefficient (edgeJet P s j) (words z)):=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
  rw [eq,←mul_sub]
  dsimp only [wordDifference,Qm]
  change (_-_) * der z = (der z/x^d)*(x^d*(_-_))
  rw [←mul_assoc,div_mul_cancel₀ _ xp.ne'];ring

theorem patternBudget {p} (d:ℕ) (f:List (Slot p)→ℝ) (V:ℝ) (v0:0≤V)
    (bound:∀r,r≤d→∀pat:Fin r→Bool,patternGrade pat=d→
      |∑lab:Fin r→Fin p,f (List.ofFn (make pat lab))|≤V):
    |boxAt d f|≤((d+1:ℕ):ℝ)*2^d*V:=by
  unfold boxAt
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have inner (r:ℕ) (hr:r∈Finset.range (d+1)): |∑pat:Fin r→Bool,if patternGrade pat=d then
      ∑lab:Fin r→Fin p,f (List.ofFn (make pat lab)) else 0|≤2^d*V:=by
    have rd:r≤d:=by have le:=Finset.mem_range.mp hr;omega
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have b (b:Fin r→Bool) (_:b∈Finset.univ):|if patternGrade b=d then
        ∑lab:Fin r→Fin p,f (List.ofFn (make b lab)) else 0|≤V:=by
      split
      · exact bound r rd b ‹_›
      · simpa using v0
    apply (Finset.sum_le_sum b).trans
    simpa using mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num) rd) v0
  simpa [mul_assoc] using Finset.sum_le_sum inner

/-- The differentiated word-sum assumption used below is an estimate only
about the Gaussian reference, independent of n, the moments and clipping. -/
def mixedGaussianBound {p} (A:Fin p→Fin p→ℝ) (B:Set (Vec p)) (H x G:ℝ) (m:ℕ):Prop:=
  ∀(r:ℕ)(pat:Fin r→Bool), patternGrade pat≤m →
    ∑lab:Fin r→Fin p, |evalWord (gaussianBoundary A B) (List.ofFn (make pat lab)) 0|≤
      (H*(patternGrade pat:ℝ))^(patternGrade pat)*G*x^(patternGrade pat)


theorem numericalFactors (d:ℕ) {H C u:ℝ} (H0:0≤H) (C0:0≤C) (u0:0≤u):
    let A:=32*exp 1*H*C
    let D:=((d+1:ℕ):ℝ)*2^d*(H*d)^d
    D*(exp 1*2^d*d*(2*(C*u))^d)≤(A*d*u)^d ∧ D*(2^d*C^d)≤(A*d)^d:=by
  intro A D
  have dj:((d+1:ℕ):ℝ)≤2^d:=by exact_mod_cast (show d+1≤2^d from Nat.lt_two_pow_self)
  have d1:(d:ℝ)≤2^d:=by exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le
  have den:(H*d)^d≥0:=pow_nonneg (mul_nonneg H0 (Nat.cast_nonneg _)) _
  have base:D≤(2:ℝ)^d*2^d*(H*d)^d:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dj (by positivity)) den
  have e1:1≤exp (1:ℝ):=one_le_exp (by norm_num)
  constructor
  · by_cases z:d=0
    · simp [z,D]
    · have e:exp (1:ℝ)≤(exp 1)^d:=by simpa using pow_le_pow_right₀ (a:=exp (1:ℝ)) e1 (show 1≤d by omega)
      have b:=mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right e (by positivity : 0≤(2:ℝ)^d)) d1
        (Nat.cast_nonneg _) (by positivity)) (pow_nonneg (by positivity : 0≤2*(C*u)) d)
      apply (mul_le_mul base b (by positivity) (by positivity)).trans_eq
      dsimp only [A]
      simp only [mul_pow];norm_num;ring_nf
      rw [show (32:ℝ)=2^5 by norm_num,←pow_mul]
      ring
  · apply (mul_le_mul_of_nonneg_right base (by positivity : 0≤(2:ℝ)^d*C^d)).trans
    rw [show (2:ℝ)^d*2^d*(H*d)^d*(2^d*C^d)=(8*H*C*d)^d by
      rw [←mul_pow,←mul_pow,←mul_pow,←mul_pow];congr 1;ring]
    apply pow_le_pow_left₀ (by positivity)
    dsimp [A];nlinarith [mul_nonneg (mul_nonneg H0 C0) (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_right e1 (mul_nonneg (mul_nonneg H0 C0) (Nat.cast_nonneg d))]

private theorem degreeError {p} (P:RowLaw p) (std:standardRows P) (A:Fin p→Fin p→ℝ) (B:Set (Vec p)) (s n m d:ℕ)
    {q τ M x H G:ℝ} (lo:(s+1:ℕ)≤q) (hi:q≤(s+2:ℕ)) (ht:1≤τ) (hM:0≤M)
    (hx:1≤x) (H0:0≤H) (G0:0≤G) (mom:momentBound P q M) (ss:1≤s) (sm:s≤m+1) (hn:0<n)
    (nBound:(n:ℝ)≤τ^3) (small:(n:ℝ)*τ^(-q)≤1) (dm:d≤m) (J:mixedGaussianBound A B H x G m):
    let C:=32*(1+M)
    let E:=32*exp 1*H*C
    let h:=(√n)⁻¹
    let v:=n*τ^(-q)
    let u:=τ*(h*x)
    let w:=h*x^3
    |boxAt d (fun z=>wordDifference P τ n m s z*evalWord (gaussianBoundary A B) z 0)|≤
      G*(v*(E*d*u)^d+∑k∈Finset.range (m+1),if 3*k≤d∧s≤d-2*k then (E*d)^d*w^(d-2*k) else 0):=by
  intro C E h v u w
  let ksum:=∑k∈Finset.range (m+1),if 3*k≤d∧s≤d-2*k then w^(d-2*k) else 0
  let V:=(H*d)^d*G*(exp 1*2^d*d*v*(2*(C*u))^d+2^d*C^d*ksum)
  have h0:0≤h:=by dsimp [h];positivity
  have v0:0≤v:=by dsimp [v];exact mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (by linarith) _)
  have c0:0≤C:=by dsimp [C];positivity
  have u0:0≤u:=by dsimp [u];positivity
  have w0:0≤w:=by dsimp [w];positivity
  have ks:0≤ksum:=by dsimp [ksum];apply Finset.sum_nonneg;intro i _;split <;> positivity
  have V0:0≤V:=by dsimp [V];positivity
  have dist (b:ℝ): (∑k∈Finset.range (m+1),if 3*k≤d∧s≤d-2*k then b*w^(d-2*k) else 0)=b*ksum:=by
    dsimp [ksum];rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;split <;>simp [*]
  have bound (r:ℕ) (rd:r≤d) (pat:Fin r→Bool) (eq:patternGrade pat=d):=
    coefficientPattern P std s n m d r lo hi ht hM hx mom ss sm hn nBound small pat eq
       (fun z=>evalWord (gaussianBoundary A B) (List.ofFn (make pat z)) 0)
       (by simpa [eq] using J r pat (eq.trans_le dm))
  refine le_trans (patternBudget d _ V V0 ?_) ?_
  · intro r rd pat eq;apply (bound r rd pat eq).trans
    dsimp only [V]
    rw [show (∑k∈Finset.range (m+1),if 3*k≤d∧s≤d-2*k then 2^r*C^d*w^(d-2*k) else 0)=(2^r*C^d)*ksum from dist _]
    have l2: (2:ℝ)^r≤2^d:=pow_le_pow_right₀ (by norm_num) rd
    have lr:(r:ℝ)≤d:=Nat.cast_le.mpr rd
    gcongr
  · rw [dist];dsimp only [V]
    obtain ⟨f1,f2⟩:=numericalFactors d H0 c0 u0
    have a:=mul_le_mul_of_nonneg_left f1 v0
    have b:=mul_le_mul_of_nonneg_right f2 ks
    have comb:=mul_le_mul_of_nonneg_left (add_le_add a b) G0
    convert comb using 1;ring


/-- Actual expansion on a rectangle. The sole input from Gaussian analysis
is the derivative bound for the centered rectangle under translation and
diagonal covariance rescaling. The reference Q_m is independent of B. -/
theorem rectanglePolynomialComparison {p} (P:RowLaw p) (std:standardRows P)
    (A:Fin p→Fin p→ℝ) (B:Set (Vec p)) (s n m:ℕ) {q τ M x H G:ℝ}
    (lo:(s+1:ℕ)≤q) (hi:q≤(s+2:ℕ)) (ht:1≤τ) (hM:0≤M) (hx:1≤x) (H1:1≤H) (G0:0≤G)
    (mom:momentBound P q M) (ss:1≤s) (cap:3*(s-1)≤m) (hn:0<n)
    (nBound:(n:ℝ)≤τ^3) (small:(n:ℝ)*τ^(-q)≤1)
    (J:mixedGaussianBound A B H x G m):
    let C:=32*exp 1*H*(32*(1+M))
    let v:=(n:ℝ)*τ^(-q)
    let w:=(√n)⁻¹*x^3
    let u:=τ*((√n)⁻¹*x)
    C*m*u≤1/2 → exp 3*((6*C)*m)^3*w≤1/2 →
    |testedQm P τ n m A B-expansion P A B s n|≤G*(2*v+2*((6*C*s)^(3*s)*w^s)):=by
  intro C v w u cutoff ratio
  have C0:0≤C:=by dsimp [C];positivity
  have C1:1≤C:=by
    dsimp [C]
    have e:=one_le_exp (show (0:ℝ)≤1 by norm_num)
    have a:=mul_le_mul e H1 (by linarith) (by positivity)
    have b:=mul_le_mul a (show 1≤1+M by linarith) (by linarith) (by positivity)
    nlinarith
  have v0:0≤v:=mul_nonneg (Nat.cast_nonneg n) (rpow_nonneg (by linarith) _)
  have w0:0≤w:=by dsimp [w];positivity
  have u0:0≤u:=by dsimp [u];positivity
  have cc:(∑d∈Finset.range (m+1),v*(C*d*u)^d)≤2*v:=by
    rw [Finset.sum_range_succ'];simp only [Nat.cast_zero,mul_zero,zero_mul,pow_zero,mul_one]
    have bound:=cutoffSummability m C0 u0 v0 cutoff
    linarith
  have gg:=genuineSummability ss C1 w0 ratio
  rw [testedDifference _ _ _ _ _ _ _ ss cap,boxAction]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have b:=Finset.sum_le_sum (s:=Finset.range (m+1)) (fun d hd=>degreeError P std A B s n m d lo hi ht hM hx
    (show 0≤H by linarith) G0 mom ss (by omega) hn nBound small (by have h:=Finset.mem_range.mp hd;omega) J)
  apply b.trans
  change (∑d∈Finset.range (m+1),G*(v*(C*d*u)^d+
    ∑k∈Finset.range (m+1),if 3*k≤d∧s≤d-2*k then (C*d)^d*w^(d-2*k) else 0))≤_
  rw [←Finset.mul_sum,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add cc gg) G0

end SelfNormalized.RowCoefficient
