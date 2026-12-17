import RealSourceJet
section
open MeasureTheory Complex
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OperatorCylinder
open SelfNormalized.GaussianSymbols SelfNormalized.Specification

def supportSize {k} (P:RealSourcePoly k) := Fintype.card (↥P.support)
private def selectSlot {k} (P:RealSourcePoly k) := (Fintype.equivFin (↥P.support)).symm
def exponentOf {k} (P:RealSourcePoly k) (i:Fin (supportSize P)) (j:Fin k) := ((selectSlot P i).val) j
def coeffOf {k} (P:RealSourcePoly k) (i:Fin (supportSize P)) := P.coeff (selectSlot P i).val

theorem exponents_injective {k} (P:RealSourcePoly k) : Function.Injective (exponentOf P) := by
  intro i j hij
  apply (selectSlot P).injective
  apply Subtype.ext
  exact DFunLike.ext _ _ (fun u=>congrFun hij u)

theorem exponent_degree {k} (P:RealSourcePoly k) (i:Fin (supportSize P)) :
    (∑ j,exponentOf P i j)≤P.totalDegree := by
  let b:=selectSlot P i
  have h:=MvPolynomial.le_totalDegree b.property
  rw [Finsupp.sum_fintype _ (fun (_:Fin k) (e:ℕ)=>e) (fun _=>rfl)] at h
  exact h

/-- Extract the unique finite array of actual monomials, automatically combining
equal powers before the polydisk Parseval bound is used. -/
theorem ordinary_eval {k} (P:RealSourcePoly k) (z:Plane k) :
    ordinaryPolynomial (fun i=>(coeffOf P i:ℂ)) (exponentOf P) z=applySource z P := by
  classical
  let W (b : Fin k →₀ ℕ) := ((P.coeff b : ℝ):ℂ)*∏j,z j^b j
  have link : ordinaryPolynomial (fun i=>(coeffOf P i:ℂ)) (exponentOf P) z =
      ∑ b:↥P.support,W b.val := (selectSlot P).sum_comp (fun b=>W b.val)
  rw [link,Finset.sum_coe_sort]
  calc
    ∑ x ∈ P.support,W x = ∑ x ∈ P.support,applySource z (MvPolynomial.monomial x (P.coeff x)) := by
      apply Finset.sum_congr rfl; intro x _
      rw [applySource,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun i=>pow_zero _)]
      rfl
    _ = applySource z P := by rw [←map_sum,MvPolynomial.support_sum_monomial_coeff]

def whitePoly {k} (B:Matrix (Fin k) (Fin k) ℝ) (P : RealSourcePoly k) :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j=>∑ l,MvPolynomial.C (B l j)*MvPolynomial.X l) P

theorem white_eval {k} (B:Matrix (Fin k) (Fin k) ℝ) (P : RealSourcePoly k) (z:Plane k) :
    applySource z (whitePoly B P)=applySource (fun j=>∑ l,(B l j:ℂ)*z l) P := by
  classical
  unfold whitePoly applySource
  rw [MvPolynomial.map_eval₂Hom]
  congr 1
  ext x <;> simp [MvPolynomial.eval₂Hom_X',map_sum,map_mul]

private theorem linearDegree {k} (B:Matrix (Fin k) (Fin k) ℝ) (j:Fin k) :
    (∑ l,MvPolynomial.C (B l j)*MvPolynomial.X l : RealSourcePoly k).totalDegree≤1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply (MvPolynomial.totalDegree_mul ..).trans
  rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X]

theorem white_degree {k} (B:Matrix (Fin k) (Fin k) ℝ) (P : RealSourcePoly k) :
    (whitePoly B P).totalDegree≤P.totalDegree := by
  classical
  let L:=fun j=> ∑ l,MvPolynomial.C (B l j)*MvPolynomial.X l
  let F : RealSourcePoly k →+* RealSourcePoly k := MvPolynomial.eval₂Hom MvPolynomial.C L
  change (F P).totalDegree ≤ P.totalDegree
  conv_lhs => rw [P.as_sum,map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro x hx
  rw [show F (MvPolynomial.monomial x (P.coeff x)) = MvPolynomial.C (P.coeff x)*∏j, L j^x j by
    unfold F;rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun i=>pow_zero _)]]
  apply (MvPolynomial.totalDegree_mul ..).trans
  rw [MvPolynomial.totalDegree_C,zero_add]
  apply (MvPolynomial.totalDegree_finset_prod ..).trans
  have h := MvPolynomial.le_totalDegree hx
  rw [Finsupp.sum_fintype _ (fun (_:Fin k) (e:ℕ)=>e) (fun _=>rfl)] at h
  apply le_trans _ h
  apply Finset.sum_le_sum;intro i _
  apply (MvPolynomial.totalDegree_pow ..).trans
  simpa using Nat.mul_le_mul_left (x i) (linearDegree B i)

private theorem family_length {p n} (w:Fin n→List (Slot p)) : (familyWord w).length=∑i,(w i).length := by
  induction n with
  | zero=>simp [familyWord]
  | succ n ih=>
    rw [Fin.sum_univ_succ]
    simpa [familyWord,List.ofFn_succ] using (congrArg (fun x=>(w 0).length+x) (ih (fun j=>w j.succ)))

/-- The canonical whitened polynomial for the literal data-dependent projection
has degree no larger than the chosen radial truncation order. -/
theorem projected_jet_degree {k m:ℕ} {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (U V:Fin k→Ω→ℝ) (R B:Matrix (Fin k) (Fin k) ℝ) (s t:Vec k) :
    (whitePoly B (jetPoly s t (sampleProjectedTerms (m:=m) μ U V R))).totalDegree≤m := by
  apply (white_degree ..).trans
  apply jetPoly_degree
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  change (sampleArrayWord _ _ i.2.2).length ≤ m
  rw [sampleArrayWord,List.length_append,family_length,family_length]
  have uu (j:Fin i.2.1.val.1) : (numeratorWord (i.2.2.1 j)).length=1 := rfl
  have vv (j:Fin i.2.1.val.2) : (squareWord (i.2.2.2 j)).length≤2 := by
    cases h:i.2.2.2 j <;> simp [squareWord]
  have ub:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>vv j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at ub
  simp only [uu,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  have eq := i.2.1.property
  have im := i.1.isLt
  omega
end SelfNormalized.OperatorCylinder
end
end
