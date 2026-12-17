import MarkPolynomial
import WickContour
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
noncomputable section
namespace SelfNormalized.OperatorCylinder
open SelfNormalized.ProjectionDisk SelfNormalized.Specification

abbrev RealSourcePoly (p : ℕ) := MvPolynomial (Fin p) ℝ
def applySource {p} (z:Plane p) : RealSourcePoly p →+* ℂ := MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) z
def markPoly {p} (r:ℕ) (v : RealSourcePoly p) : RealSourcePoly p :=
  ∑ h : OrderedFinpartition r,
    MvPolynomial.C (∏ j,(iteratedDeriv (h.partSize j) rootDisplacement 0).re) * (-v)^h.length
def wordPoly {p} (s t:Vec p) (w:List (Slot p)) : RealSourcePoly p :=
  (∏ i,MvPolynomial.X i ^ w.count (.inl i)) *
    ∏ i,markPoly (w.count (.inr i)) (MvPolynomial.C (s i*t i)*MvPolynomial.X i)
def jetPoly {p} (s t:Vec p) (C:Terms p) : RealSourcePoly p :=
  (C.map (fun e=>MvPolynomial.C e.1*wordPoly s t e.2)).sum

private theorem markPoly_eval {p} (z:Plane p) (d:ℕ) (v:RealSourcePoly p) :
    applySource z (markPoly d v)=iteratedDeriv d (unitMark (applySource z v)) 0 := by
  rw [markShape_eval]
  simp only [markPoly,markShape,map_sum,map_mul,map_pow,map_neg,applySource,MvPolynomial.eval₂Hom_C,
    Polynomial.eval₂_finset_sum,Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,
    Polynomial.eval₂_neg,Polynomial.eval₂_X]

theorem wordPoly_symbol {p} (A:Matrix (Fin p) (Fin p) ℝ) (s t:Vec p) (z:Plane p) (w:List (Slot p)) :
    cWord (fun v=>Complex.exp (∑i,z i*(v (.inl i):ℂ))*
      exactMark (fun i=>((s i*t i:ℝ):ℂ)*z i) (fun i=>(v (.inr i):ℂ))*symbolGen A z) w 0 =
      symbolGen A z*applySource z (wordPoly s t w) := by
  let c : Plane p := fun i=>((s i*t i:ℝ):ℂ)*z i
  let f : Slot p→ℂ→ℂ := Sum.elim (fun i u=>Complex.exp (z i*u)) (fun i=>unitMark (c i))
  have rep : (fun v:Params p=>Complex.exp (∑i,z i*(v (.inl i):ℂ))*
      exactMark c (fun i=>(v (.inr i):ℂ))*symbolGen A z) =
      (fun v=>symbolGen A z*∏i,f i (v i:ℂ)) := by
    funext v;rw [Fintype.prod_sum_type,exactMark_separate,Complex.exp_sum];dsimp [f];ring
  have hf (i:Slot p) (u:ℂ) (hu:‖u‖<1) : AnalyticAt ℂ (f i) u := by
    cases i with
    | inl i=>have H : Differentiable ℂ (f (.inl i)) := by dsimp [f];fun_prop
             exact H.analyticAt _
    | inr i=>exact unitMark_hol _ _ hu
  rw [rep,separated_cWord f hf (symbolGen A z) w 0 (by simp)]
  have xx (i:Fin p) : applySource z (MvPolynomial.X i)=z i := MvPolynomial.eval₂Hom_X' _ _ _
  have castR (r:ℝ) : (algebraMap ℝ ℂ) r=(r:ℂ) := rfl
  have coord (i:Fin p) : applySource z (markPoly (w.count (.inr i))
      (MvPolynomial.C (s i)*MvPolynomial.C (t i)*MvPolynomial.X i))=
      iteratedDeriv (w.count (.inr i)) (unitMark (c i)) 0 := by
    rw [markPoly_eval]; simp only [applySource,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',c,castR,Complex.ofReal_mul]
  simp only [Fintype.prod_sum_type,Pi.zero_apply,Complex.ofReal_zero,f,Sum.elim_inl,Sum.elim_inr,
    exp_linear_iterate,mul_zero,Complex.exp_zero,mul_one,wordPoly,map_mul,map_prod,map_pow,coord,xx]

/-- The physical word array has a canonical multivariate polynomial with real
coefficients. Its value agrees with the full complex signed orthant symbol. -/
theorem jetPoly_symbol {p} (A:Matrix (Fin p) (Fin p) ℝ) (s t:Vec p) (C:Terms p) (z:Plane p) :
    orthantJetSymbol A s t C z=symbolGen A z*applySource z (jetPoly s t C) := by
  induction C with
  | nil => simp [orthantJetSymbol,jetPoly]
  | cons x C ih =>
    simp only [orthantJetSymbol,List.map_cons,List.sum_cons,wordPoly_symbol] at ih ⊢
    change _+_=symbolGen A z*applySource z (MvPolynomial.C x.1*wordPoly s t x.2 + jetPoly s t C)
    have castR (r:ℝ) : (algebraMap ℝ ℂ) r=(r:ℂ) := rfl
    rw [ih,map_add,map_mul];simp only [applySource,MvPolynomial.eval₂Hom_C,castR];ring

private theorem total_mark {p} (d:ℕ) (v:RealSourcePoly p) (hv:v.totalDegree≤1) :
    (markPoly d v).totalDegree≤d := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro c _
  apply (MvPolynomial.totalDegree_mul ..).trans
  rw [MvPolynomial.totalDegree_C,zero_add]
  apply (MvPolynomial.totalDegree_pow ..).trans
  have hneg:=MvPolynomial.totalDegree_neg v
  rw [hneg]
  simpa [mul_comm] using (Nat.mul_le_mul_left c.length hv).trans (by simpa using c.length_le)

private theorem word_counts {p} (w:List (Slot p)) :
    (∑ i:Fin p,w.count (.inl i))+(∑ i:Fin p,w.count (.inr i))=w.length := by
  have be (u v:Slot p) : (u==v)=true ↔ u=v := by
    cases u with
    | inl u =>
      cases v with
      | inl v => change (u==v)=true ↔ Sum.inl u=Sum.inl v; simp
      | inr v => change false=true ↔ Sum.inl u=Sum.inr v; simp
    | inr u =>
      cases v with
      | inl v => change false=true ↔ Sum.inr u=Sum.inl v; simp
      | inr v => change (u==v)=true ↔ Sum.inr u=Sum.inr v; simp
  have cc (j : Slot p) : (w:Multiset (Slot p)).count j=w.count j := by
    induction w with
    | nil=>simp
    | cons x w ih=>
      change (x ::ₘ (w:Multiset (Slot p))).count j=(x::w).count j
      rw [Multiset.count_cons,List.count_cons,ih]
      by_cases hx:x=j
      · simp [hx,(be j j).mpr rfl]
      · have bf : (x==j)=false := Bool.eq_false_iff.mpr (fun h=>hx ((be x j).mp h))
        simp [hx,Ne.symm hx,bf]
  have h := Multiset.sum_count_eq_card (s:=Finset.univ) (fun _ _=>Finset.mem_univ _) (m:=(w:Multiset (Slot p)))
  simpa only [Fintype.sum_sum_type,cc,Multiset.coe_card] using h

theorem wordPoly_degree {p} (s t:Vec p) (w:List (Slot p)) :
    (wordPoly s t w).totalDegree≤w.length := by
  unfold wordPoly
  apply (MvPolynomial.totalDegree_mul ..).trans
  rw [←word_counts w]
  apply add_le_add
  · apply (MvPolynomial.totalDegree_finset_prod ..).trans
    apply Finset.sum_le_sum;intro i _
    apply (MvPolynomial.totalDegree_pow ..).trans
    simp [MvPolynomial.totalDegree_X]
  · apply (MvPolynomial.totalDegree_finset_prod ..).trans
    apply Finset.sum_le_sum;intro i _
    apply total_mark
    apply (MvPolynomial.totalDegree_mul ..).trans
    rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X]

theorem jetPoly_degree {p m} (s t:Vec p) (C:Terms p) (cap:∀e∈C,e.2.length≤m) :
    (jetPoly s t C).totalDegree≤m := by
  induction C with
  | nil=>simp [jetPoly]
  | cons x C ih=>
    change (MvPolynomial.C x.1*wordPoly s t x.2+jetPoly s t C).totalDegree≤m
    apply (MvPolynomial.totalDegree_add ..).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_mul ..).trans
      simpa [MvPolynomial.totalDegree_C] using (wordPoly_degree s t x.2).trans (cap x (List.mem_cons_self))
    · exact ih (fun e he=>cap e (List.mem_cons_of_mem _ he))
end SelfNormalized.OperatorCylinder
end
end
