import EmpiricalMomentKernel
import IidTilt
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification

/-- Disjoint centers, one fresh leaf per factor. For a fourth moment use
one center with four leaves; for two cubic moments use two centers and six leaves. -/
def star {s d p:ℕ} (g:Fin d→Fin s) (c:Fin d→Fin p) :=
  differenceKernel (fun v=>(g v).castAdd d) (fun v=>Fin.natAdd s v) c

private def split {s d:ℕ} (E:Type*) [MeasurableSpace E] : (Fin (s+d)→E) ≃ᵐ ((Fin s→E)×(Fin d→E)) :=
  ((MeasurableEquiv.piCongrLeft (fun _:Fin (s+d)=>E) finSumFinEquiv).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _:Fin s ⊕ Fin d=>E))

private theorem left_split {s d:ℕ}{E:Type*}[MeasurableSpace E](y:Fin (s+d)→E)(i:Fin s):
    (split E y).1 i=y (i.castAdd d):=rfl
private theorem right_split {s d:ℕ}{E:Type*}[MeasurableSpace E](y:Fin (s+d)→E)(i:Fin d):
    (split E y).2 i=y (Fin.natAdd s i):=rfl

/-- The exact with-replacement kernel average of a product of centered moments
is the actual empirical product, including its empirical centering. -/
theorem finite_star {s d n p:ℕ}(hn:0<n)(g:Fin d→Fin s)(c:Fin d→Fin p)(x:Rows n p):
    (∑i:Fin (s+d)→Fin n,star g c (fun t=>x (i t)))/(n:ℝ)^(s+d)=
      ∏l:Fin s, ((∑i:Fin n,∏v:Fin d with g v=l,centered x i (c v))/(n:ℝ)):=by
  classical
  have np:(n:ℝ)≠0:=by positivity
  let e:=split (s:=s) (d:=d) (Fin n)
  let F:=fun ab:(Fin s→Fin n)×(Fin d→Fin n)=>∏v:Fin d,(x (ab.1 (g v)) (c v)-x (ab.2 v) (c v))
  have reorder:(∑i:Fin (s+d)→Fin n,star g c (fun t=>x (i t)))=∑ab,F ab:=e.toEquiv.sum_comp F
  rw [reorder,Fintype.sum_prod_type]
  have bsum(α:Fin s→Fin n):(∑β:Fin d→Fin n,F (α,β))=(n:ℝ)^d*∏v,centered x (α (g v)) (c v):=by
    dsimp only [F]
    rw [←Fintype.prod_sum (fun (v:Fin d) (i:Fin n)=>x (α (g v)) (c v)-x i (c v))]
    have term(v:Fin d):(∑i:Fin n,(x (α (g v)) (c v)-x i (c v)))=(n:ℝ)*centered x (α (g v)) (c v):=by
      rw [sum_sub_distrib];simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,centered];field_simp;ring
    simp only [term,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  simp_rw [bsum]
  rw [←Finset.mul_sum]
  let H:=fun (l:Fin s) (i:Fin n)=>∏v:Fin d with g v=l,centered x i (c v)
  have regroup(α:Fin s→Fin n):(∏v,centered x (α (g v)) (c v))=∏l,H l (α l):=by
    rw [←Finset.prod_fiberwise Finset.univ g]
    apply prod_congr rfl;intro l _
    apply prod_congr rfl;intro v hv
    rw [(mem_filter.mp hv).2]
  simp_rw [regroup]
  rw [←Fintype.prod_sum,Finset.prod_div_distrib]
  simp only [H,prod_const,card_univ,Fintype.card_fin]
  rw [pow_add];field_simp;ring

private theorem fold_integrals {d:ℕ} {E:Type*}[MeasurableSpace E](μ:Measure E)[IsProbabilityMeasure μ]
  (f:Fin d→E→ℝ):(∫y:Fin d→E,∏v,f v (y v) ∂Measure.pi (fun _=>μ))=∏v,∫y,f v y ∂μ:=by
  letI : MeasureSpace E:=⟨μ⟩
  letI:IsProbabilityMeasure (volume:Measure E):=inferInstanceAs (IsProbabilityMeasure μ)
  exact integral_fintype_prod_eq_prod (Fin d) f

/-- The same identity at the population, with independent coordinates indexed
by separate *rows*. All dependence within a row is retained. -/
theorem integrated_star {s d p:ℕ}(g:Fin d→Fin s)(c:Fin d→Fin p)(dp:0<d)(d6:d≤6)
    (P:RowLaw p){M:ℝ}(mom:momentBound P 6 M):
   let μ:Measure (Vec p):=P
   (∫y:Fin (s+d)→Vec p,star g c y ∂Measure.pi (fun _=>μ))=
      ∏l:Fin s,∫u:Vec p,∏v:Fin d with g v=l,(u (c v)-∫z:Vec p,z (c v) ∂μ) ∂μ:=by
  intro μ
  letI:IsProbabilityMeasure μ:=P.2
  let e:=split (s:=s) (d:=d) (Vec p)
  let joint:Measure ((Fin s→Vec p)×(Fin d→Vec p)):=(Measure.pi (fun _:Fin s=>μ)).prod (Measure.pi (fun _:Fin d=>μ))
  let F:=fun ab:(Fin s→Vec p)×(Fin d→Vec p)=>∏v:Fin d,(ab.1 (g v) (c v)-ab.2 v (c v))
  have mp:MeasurePreserving e (Measure.pi (fun _=>μ)) joint:=IidTilt.split_halves μ s d
  have mF:Measurable F:=by dsimp [F];fun_prop
  have gi:Integrable F joint:=(mp.integrable_comp mF.aestronglyMeasurable).mp
    (integrated_kernel (fun v=>(g v).castAdd d) (fun v=>Fin.natAdd s v) c dp d6 P mom (fun i=>i)).1
  have eq:=mp.integral_comp' F
  change (∫y,F (e y) ∂Measure.pi (fun _=>μ))=_
  rw [eq,integral_prod _ gi]
  have l1(j:Fin p):Integrable (fun z:Vec p=>z j) μ:=by
    have ms:Measurable (fun z:Vec p=>z j):=measurable_pi_apply j
    have mg:Integrable (fun z:Vec p=>1+|z j|^(6:ℝ)) μ:=(integrable_const _).add (mom j).1
    apply mg.mono' ms.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs]
    rcases le_total |z j| 1 with h|h
    · linarith [Real.rpow_nonneg (abs_nonneg (z j)) (6:ℝ)]
    · have bound:=Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ)≤6)
      rw [Real.rpow_one] at bound;linarith
  dsimp only [F]
  have fold(α:Fin s→Vec p): (∫ y:Fin d→Vec p,∏v:Fin d,(α (g v) (c v)-y v (c v)) ∂Measure.pi (fun _=>μ))=∏v:Fin d,∫z:Vec p,(α (g v) (c v)-z (c v)) ∂μ:=fold_integrals μ (fun v z=>α (g v) (c v)-z (c v))
  simp_rw [fold]
  have rm(j:Fin p)(a:ℝ):(∫z:Vec p,a-z j ∂μ)=a-∫z:Vec p,z j ∂μ:=by
    rw [integral_sub (integrable_const _) (l1 j),integral_const,measureReal_univ_eq_one,one_smul]
  simp_rw [rm]
  let H:=fun (l:Fin s) (u:Vec p)=>∏v:Fin d with g v=l,(u (c v)-∫z:Vec p,z (c v) ∂μ)
  have block(α:Fin s→Vec p):(∏v,(α (g v) (c v)-∫z:Vec p,z (c v) ∂μ))=∏l,H l (α l):=by
    rw [←Finset.prod_fiberwise Finset.univ g];apply prod_congr rfl;intro l _
    apply prod_congr rfl;intro v hv;rw [(mem_filter.mp hv).2]
  simp_rw [block]
  exact fold_integrals μ H

end SelfNormalized.EmpiricalPrepivot
