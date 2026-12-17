import Total
import Zero
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments Real MeasureTheory
open scoped BigOperators

private theorem referenceAtWords {p} (A:Fin p→Fin p→ℝ) (B:Set (Vec p)) (m:ℕ):
    boxAction m (fun w=>(if w=[] then (1:ℝ) else 0)*evalWord (gaussianBoundary A B) w 0)=gaussianBoundary A B 0:=by
  have h:=termsAction m ([(1,[])]:Terms p) (fun w=>evalWord (gaussianBoundary A B) w 0) (by simp [grade])
  simpa [wordCoefficient,eq_comm,evalWord] using h

theorem zeroRectanglePolynomialComparison {p} (P:RowLaw p) (std:standardRows P)
    (A:Fin p→Fin p→ℝ) (B:Set (Vec p)) (n m:ℕ) {q τ M x H G:ℝ}
    (lo:3≤q) (hi:q≤4) (ht:1≤τ) (hM:0≤M) (hx:1≤x) (H0:0≤H) (G0:0≤G) (mom:momentBound P q M)
    (third:∀i j k,(∫z:Vec p,z i*z j*z k ∂(P:Measure _))=0)
    (small:(n:ℝ)*τ^(-q)≤1) (J:mixedGaussianBound A B H x G m):
    let C:=32*exp 1*H*(32*(1+M))
    let v:=(n:ℝ)*τ^(-q)
    let u:=τ*((√n)⁻¹*x)
    C*m*u≤1/2 →
    |testedQm P τ n m A B-expansion P A B 2 n|≤2*G*v:=by
  intro C v u cutoff
  let h:=(√n)⁻¹
  let K:=32*(1+M)
  let W:=fun w:List (Slot p)=>Qm P τ n m w-(if w=[] then (1:ℝ) else 0)
  let D:=fun w:List (Slot p)=>evalWord (gaussianBoundary A B) w 0
  have h0:0≤h:=by dsimp [h];positivity
  have v0:0≤v:=mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (by linarith) _)
  have K0:0≤K:=by dsimp [K];positivity
  have u0:0≤u:=by dsimp [u];positivity
  have C0:0≤C:=by dsimp [C];positivity
  have word (z:List (Slot p)):x^(grade degree z)*|W z|≤exp 1*2^z.length*z.length*v*(K*u)^(grade degree z):=by
    have b:=zeroPhysicalWord P n m lo hi ht hM (mul_nonneg h0 (by linarith : 0≤x)) mom std third small z
    dsimp only at b
    rw [scaleWordExp] at b
    have adjust: x^(grade degree z)*(if z=[] then (1:ℝ) else 0)=(if z=[] then 1 else 0):=by
      by_cases e:z=[] <;> simp [e,grade]
    change |x^(grade degree z)*Qm P τ n m z-(if z=[] then 1 else 0)|≤_ at b
    change x^(grade degree z)*|(Qm P τ n m z-(if z=[] then 1 else 0))|≤_
    rw [←abs_of_nonneg (pow_nonneg (by linarith : 0≤x) (grade degree z)),←abs_mul,mul_sub,adjust]
    exact b
  have atDegree (d:ℕ) (dm:d≤m): |boxAt d (fun z=>W z*D z)|≤G*(v*(C*d*u)^d):=by
    let E:=exp 1*2^d*d*v*(2*(K*u))^d
    have E0:0≤E:=by dsimp [E];positivity
    have aux (r:ℕ) (rd:r≤d) (pat:Fin r→Bool) (e:patternGrade pat=d):
        |∑lab:Fin r→Fin p,(fun z=>W z*D z) (List.ofFn (make pat lab))|≤(H*d)^d*G*E:=by
      let z:=fun lab:Fin r→Fin p=>List.ofFn (make pat lab)
      have deg (lab):grade degree (z lab)=d:=(makeDegree pat lab).trans e
      have rl:(r:ℝ)≤d:=Nat.cast_le.mpr rd
      have p2:(2:ℝ)^r≤2^d:=pow_le_pow_right₀ (by norm_num) rd
      have up:K*u≤2*(K*u):=le_mul_of_one_le_left (mul_nonneg K0 u0) (by norm_num)
      have er (lab):x^d*|W (z lab)|≤E:=by
        have b:=word (z lab);rw [deg] at b
        have zl:(z lab).length=r:=List.length_ofFn
        rw [zl] at b
        apply b.trans;dsimp only [E];gcongr
      have hder:∑lab,|D (z lab)|≤(H*d)^d*G*x^d:=by simpa [e,D,z] using J r pat (e.trans_le dm)
      have xp:0<x^d:=pow_pos (by linarith) _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simp_rw [abs_mul]
      have we (lab): |W (z lab)|≤E/x^d:=(le_div_iff₀ xp).mpr (by rw [mul_comm];exact er lab)
      have step:=Finset.sum_le_sum (s:=Finset.univ) (fun lab _=>mul_le_mul_of_nonneg_right
        (we lab) (abs_nonneg (D (z lab))))
      apply step.trans
      rw [←Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left hder (div_nonneg E0 xp.le)).trans_eq
      field_simp;ring
    apply (patternBudget d _ _ (by positivity : 0≤(H*d)^d*G*E) aux).trans
    obtain ⟨f,_⟩:=numericalFactors (C:=K) d H0 K0 u0
    have b:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f v0) G0
    dsimp only [E]
    convert b using 1;ring
  have eq: testedQm P τ n m A B-expansion P A B 2 n=boxAction m (fun z=>W z*D z):=by
    rw [CubicWord.zeroExpansion P lo mom std third A B n,←referenceAtWords A B m,testedQm]
    dsimp only [W,D]
    simp_rw [sub_mul,sub_eq_add_neg];rw [boxActionAdd]
    congr 1
    simpa only [neg_one_mul] using (boxActionSmul m (-1) (fun z=>(if z=[] then (1:ℝ) else 0)*evalWord (gaussianBoundary A B) z 0)).symm
  rw [eq,boxAction];apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun d hd=>atDegree d (by have e:=Finset.mem_range.mp hd;omega))).trans
  rw [←Finset.mul_sum,Finset.sum_range_succ'];simp only [Nat.cast_zero,mul_zero,zero_mul,pow_zero,mul_one]
  have bs:=cutoffSummability m C0 u0 v0 cutoff
  apply (mul_le_mul_of_nonneg_left (add_le_add_right bs v) G0).trans_eq;ring

end SelfNormalized.RowCoefficient
