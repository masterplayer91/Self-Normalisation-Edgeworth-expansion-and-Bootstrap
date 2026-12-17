import MatchedQm
import TestedTerms

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.RowCoefficient
open Specification Experiments ProjectionDisk OperatorCylinder

theorem sample_terms_scalar {p m:ℕ} {Ω ι κ:Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ:Measure Ω) [IsFiniteMeasure μ] (U:ι→Ω→ℝ) (V:κ→Ω→ℝ) (u:ι→List (Slot p)) (v:κ→List (Slot p))
    (hu:∀i,Measurable (U i)) (hv:∀i,Measurable (V i)) (K:ℝ) (hk:0≤K)
    (bu:∀i x,‖U i x‖≤K) (bv:∀i x,‖V i x‖≤K) (z b:Plane p) :
    termsAt (Sum.elim z b) (literalTerms (m:=m) μ U V u v) =
      ∑d∈Finset.range (m+1),markedRowCoefficient μ (powerTerm U u z b) (powerTerm V v z b) d := by
  unfold termsAt literalTerms realTerms
  simp only [List.map_map,Finset.sum_map_toList,Function.comp_apply]
  rw [Finset.sum_range]
  simp only [Fintype.sum_sigma]
  apply Finset.sum_congr rfl;intro d _
  symm;change (∑'h:rowDegree d.val,_) = _
  rw [tsum_fintype]
  apply Finset.sum_congr rfl;intro h _
  rw [sample_array_expansion μ U V u v hu hv K hk bu bv]
  simp only [wordEval_letters]

def iidTotal {p n} (τ:ℝ) (i:Slot p) (x:Fin n→Vec p):ℝ :=
   ((Real.sqrt n)⁻¹)^degree i*∑j,feature (cutVec τ (x j)) i
def iidCov {p} (P:RowLaw p) (n:ℕ) (i j:Fin p):ℝ :=
   (n:ℝ)*((Real.sqrt n)⁻¹)^2*correl P i j

def iidMomentTerms {p} (P:RowLaw p) (τ:ℝ) (n m:ℕ):Terms p :=
    sampleProjectedTerms (m:=m) (Measure.pi fun _:Fin n=>(P:Measure (Vec p)))
      (fun i=>iidTotal τ (.inl i)) (fun i=>iidTotal τ (.inr i)) (iidCov P n)
def allQmTerms {p} (P:RowLaw p) (τ:ℝ) (n m:ℕ):Terms p :=
    (List.range (m+1)).flatMap (QmTerms P τ n m)

theorem eval_allQm {p} (P:RowLaw p) (τ:ℝ) (n m:ℕ) (z:Slot p→ℂ):
    termsAt z (allQmTerms P τ n m)=∑d∈Finset.range (m+1),termsAt z (QmTerms P τ n m d) := by
  unfold allQmTerms termsAt
  rw [flat_sum_at,←List.sum_toFinset _ List.nodup_range]
  congr 1;ext i;simp

theorem iid_terms_evaluation {p} (P:RowLaw p) (std:standardRows P) (τ:ℝ) (n m:ℕ) (z:Slot p→ℂ) :
    termsAt z (iidMomentTerms P τ n m) = termsAt z (allQmTerms P τ n m) := by
  let a:=fun i:Fin p=>z (.inl i)
  let b:=fun i:Fin p=>z (.inr i)
  let Y:=cutVec (p:=p) τ
  let h:ℝ:=(Real.sqrt n)⁻¹
  let U:=fun i:Fin p=>iidTotal (n:=n) τ (.inl i)
  let V:=fun i:Fin p=>iidTotal (n:=n) τ (.inr i)
  let Q:=squareData V (iidCov P n)
  let μ:=Measure.pi fun _:Fin n=>(P:Measure (Vec p))
  have feat (i:Slot p):Measurable (fun x:Vec p=>feature (Y x) i) := by
    have mm:Measurable (fun x:Vec p=>feature x i) :=by cases i <;> simp [feature] <;>fun_prop
    exact mm.comp (cutoffMeasurable _ _)
  have mm (i:Slot p):Measurable (iidTotal (n:=n) τ i) := by
    exact (Finset.measurable_sum _ (fun j _=>(feat i).comp (measurable_pi_apply j))).const_mul _
  let L:ℝ:=|τ|+|τ|^2+1
  let K:ℝ:=(∑i:Slot p,‖h^degree i‖*(n*L)) + ∑ i:Fin p,∑j:Fin p,‖-iidCov P n i j/2‖
  have L0 : 0≤L :=by unfold L;positivity
  have u0 (i:Slot p):0≤‖h^degree i‖*(n*L) :=by positivity
  have a0:0≤∑i:Slot p,‖h^degree i‖*(n*L):=Finset.sum_nonneg fun i _=>u0 i
  have s0(i:Fin p):0≤∑j:Fin p,‖-iidCov P n i j/2‖:=Finset.sum_nonneg fun _ _=>norm_nonneg _
  have q0:0≤∑i:Fin p,∑j:Fin p,‖-iidCov P n i j/2‖:=Finset.sum_nonneg fun i _=>s0 i
  have bnd (i:Slot p) (x:Fin n→Vec p):‖iidTotal τ i x‖≤K := by
    have v0:‖∑j,feature (Y (x j)) i‖≤n*L :=
      (norm_sum_le ..).trans (by simpa only [Y,L,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>cutoffFeatures τ (x j) i))
    exact (norm_mul ..).le.trans ((mul_le_mul_of_nonneg_left v0 (norm_nonneg _)).trans
       ((Finset.single_le_sum (fun j _=>u0 j) (Finset.mem_univ i)).trans (le_add_of_nonneg_right q0)))
  have qm (i:QuadIndex p):Measurable (Q i) :=by cases i with | inl j=>exact mm _ | inr j=>exact measurable_const
  have qb (i:QuadIndex p) (x:Fin n→Vec p):‖Q i x‖≤K := by
    cases i with
    | inl j=>exact bnd _ x
    | inr j=>exact ((Finset.single_le_sum (fun t _=>norm_nonneg (-iidCov P n j.1 t/2)) (Finset.mem_univ j.2)).trans
        (Finset.single_le_sum (fun l _=>s0 l) (Finset.mem_univ j.1))).trans (le_add_of_nonneg_left a0)
  have row:=sample_terms_scalar (m:=m) μ U Q numeratorWord squareWord (fun i=>mm _) qm K (add_nonneg a0 q0)
    (fun i=>bnd _) qb a b
  have zm:Sum.elim a b=z :=by funext i;cases i <;>rfl
  rw [zm] at row
  change termsAt z (literalTerms (m:=m) μ U Q numeratorWord squareWord)=_
  rw [row,eval_allQm]
  let Um:=fun x:Vec p=>(h:ℂ)*projectSlots feature z false (Y x)
  let Vm:=fun x:Vec p=>(h:ℂ)^2*projectSlots feature z true (Y x)
  have Us : powerTerm U numeratorWord a b=fun x:Fin n→Vec p=>∑i,Um (x i) := by
    funext x;rw [powerTerm_num]
    simp only [U,iidTotal,degree,Sum.elim_inl,pow_one,Complex.ofReal_mul,Complex.ofReal_sum,
      Finset.mul_sum,Um,projectSlots,Bool.false_eq_true,if_false,h]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;dsimp [a,Y];ring
  have Vs : powerTerm Q squareWord a b=fun x:Fin n→Vec p=>(∑i,Vm (x i))-
    ((n:ℂ)*(h:ℂ)^2*(∑i,∑j,a i*a j*(correl P i j:ℂ)))/2 := by
    funext x;rw [show powerTerm Q squareWord a b x = _ from powerTerm_sq V (iidCov P n) a b x]
    have c:(∑i,∑j,a i*a j*(iidCov P n i j:ℂ))=(n:ℂ)*(h:ℂ)^2*(∑i,∑j,a i*a j*(correl P i j:ℂ)) := by
      simp only [iidCov,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,Finset.mul_sum,h]
      apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
    rw [c];congr 1
    simp only [V,iidTotal,degree,Sum.elim_inr,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,
      Finset.mul_sum,Vm,projectSlots,if_true,h]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;dsimp [b,Y];ring
  rw [Us,Vs]
  apply Finset.sum_congr rfl;intro d hd
  exact iid_QmTerms P std τ n m d (by have:=Finset.mem_range.mp hd;omega) z

theorem iid_terms_at_face {p} (P:RowLaw p) (std:standardRows P) (τ:ℝ) (n m:ℕ)
    (A H:Matrix (Fin p) (Fin p) ℝ) (inv:H*(A*A.transpose)=1)
    {l:ℝ} (hl:0<l) (lo:∀x:Vec p,l*qsize x≤GaussianOrthant.bil H x x)
    (J:Finset (Fin p)) (s t:Vec p) (sg:∀i,s i*s i=1):
    ((iidMomentTerms P τ n m).map (fun e=>e.1*evalWord (gaussianBoundary A (faceSet J s t)) e.2 0)).sum =
     testedQm P τ n m A (faceSet J s t) := by
  rw [orthant_action_congr A H inv hl lo J s t sg _ _ (iid_terms_evaluation P std τ n m)]
  unfold allQmTerms
  rw [flat_sum_at,←List.sum_toFinset _ List.nodup_range]
  rw [show (List.range (m+1)).toFinset=Finset.range (m+1) by ext i;simp]
  exact QmTermsAtRectangle P std τ n m A _
end SelfNormalized.RowCoefficient
