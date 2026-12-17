import NativePhysicalExpansion
import PackedGaussianAnchor
import SixthMarkLocalization
open MeasureTheory ProbabilityTheory Real Set Finset Metric
open scoped BigOperators Matrix Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalReservoir BootstrapInterpolation EmpiricalCalibration GaussianReference EmpiricalCube CubeTensorMoments EmpiricalMoments
open PolynomialBandShift (Frame features deg)

theorem reference_scatter_eq {p k}(F:Frame p k 4)(P:RowLaw p)(A:Mat p)(h:ℝ)(fac:A*A.transpose=correl P):
    referenceScatter F P h=h^2 • packedScatter F (A*A.transpose):=by
  ext l
  change referenceScatter F P h l=h^2*packedScatter F (A*A.transpose) l
  rw [ref_scatter_entry];by_cases d:deg (F.ex l)=2
  · rw [dif_pos d]
    have e:l=quadSlot F (pairOf F l d):=(quadratic_presentation F l d).choose_spec
    conv_rhs=>rw [e,packed_scatter_quad,fac]
  · have ne:l∉Set.range (quadSlot F):=by
      rintro ⟨⟨i,j⟩,rfl⟩;apply d;exact slot_degree ..
    rw [dif_neg d]
    change 0=h^2*(if hj:l∈Set.range (quadSlot F) then _ else 0)
    rw [dif_neg ne,mul_zero]

private theorem cubic_presentation {p k}(F:Frame p k 4)(l:Fin k)(dl:deg (F.ex l)=3):
    ∃v:Fin 3→Fin p,l=packedSlot F (by decide) (by decide) v:=by
  obtain ⟨a,b,c,he⟩:=Multiset.card_eq_three.mp ((Finsupp.card_toMultiset _).trans dl)
  refine ⟨![a,b,c],F.inj ?_⟩;rw [packed_slot_eq]
  have t:=congrArg Multiset.toFinsupp he
  change (Finsupp.toMultiset (F.ex l)).toFinsupp=({a}+({b}+{c}):Multiset (Fin p)).toFinsupp at t
  simp only [Multiset.toFinsupp_add,Multiset.toFinsupp_singleton,Finsupp.toMultiset_toFinsupp] at t
  simpa [powerSlots,Fin.sum_univ_three,add_assoc] using t
private theorem quartic_presentation {p k}(F:Frame p k 4)(l:Fin k)(dl:deg (F.ex l)=4):
    ∃v:Fin 4→Fin p,l=packedSlot F (by decide) (by decide) v:=by
  have hc:((F.ex l).toMultiset).card=4:=(Finsupp.card_toMultiset _).trans dl
  obtain ⟨a,ha⟩:=Multiset.card_pos_iff_exists_mem.mp (show 0<((F.ex l).toMultiset).card by omega)
  obtain ⟨m,hm⟩:=Multiset.exists_cons_of_mem ha
  rw [hm,Multiset.card_cons] at hc
  obtain ⟨b,c,d,hb⟩:=Multiset.card_eq_three.mp (show m.card=3 by omega)
  rw [hb] at hm
  refine ⟨![a,b,c,d],F.inj ?_⟩;rw [packed_slot_eq]
  have t:=congrArg Multiset.toFinsupp hm
  change (Finsupp.toMultiset (F.ex l)).toFinsupp=({a}+({b}+({c}+{d})):Multiset (Fin p)).toFinsupp at t
  simp only [Multiset.toFinsupp_add,Multiset.toFinsupp_singleton,Finsupp.toMultiset_toFinsupp] at t
  simpa [powerSlots,Fin.sum_univ_four,add_assoc] using t

def fittedState {p k n}(F:Frame p k 4)(h:ℝ)(x:Rows n p):EV k:=
    qfitLoad (fun i=>deg (F.ex i)) h (∑i,physicalLift F h (x i))
theorem packed_sample_close {p k n:ℕ}[NeZero n](F:Frame p k 4)(P:RowLaw p)(A:Mat p)(std:standardRows P)
    (fac:A*A.transpose=correl P)(x:Rows n p){h δ:ℝ}(sc:h^2=(n:ℝ)⁻¹)(ep:0≤δ)
    (lo:∀j,|ravg (scatterTest j) x-∫z,scatterTest j z ∂(P:Measure (Vec p))|≤δ)
    (t3:∀a b c,|V₃ h x a b c|≤δ)(t4:∀a b c d,|V₄ h x a b c d|≤δ):
    ‖fittedState F h x-packedScatter F (A*A.transpose)‖≤sqrt k*δ:=by
  let S:=fittedState F h x;let R:=packedScatter F (A*A.transpose)
  have g:gatherData F S=obsData h x:=gather_sample_exact F h x
  have ag:=packed_anchor_gather F A
  apply (sup_bounds (S-R)).2.trans (mul_le_mul_of_nonneg_left _ (sqrt_nonneg _))
  apply (pi_norm_le_iff_of_nonneg ep).2;intro i
  change |S i-R i|≤δ
  have pos:=degree_pos_frame F i;have up:=F.bound i
  have cases:deg (F.ex i)=1 ∨ deg (F.ex i)=2 ∨ deg (F.ex i)=3 ∨ deg (F.ex i)=4:=by omega
  rcases cases with e|e|e|e
  · obtain ⟨j,rfl⟩:=linear_presentation F i e
    have one:=congrArg (fun Y:QuarticData p=>Y.1 j) g
    have zero:=congrArg (fun Y:QuarticData p=>Y.1 j) ag
    change S (packedLin F j)=h*(h*∑i,x i j) at one
    change R (packedLin F j)=0 at zero
    have near:=lo (Sum.inl j);change |(n:ℝ)⁻¹*(∑i,x i j)-(∫y:Vec p,y j ∂(P:Measure (Vec p)))|≤δ at near
    rw [(std j).1] at near;rw [one,zero,←mul_assoc,←sq,sc];exact near
  · obtain ⟨⟨a,b⟩,rfl⟩:=quadratic_presentation F i e
    have one:=congrArg (fun Y:QuarticData p=>Y.2.1 a b) g
    have base:=congrArg (fun Y:QuarticData p=>Y.2.1 a b) ag
    change S (quadSlot F (a,b))=V₂ h x a b at one
    change R (quadSlot F (a,b))=(A*A.transpose) a b at base
    change |S (quadSlot F (a,b))-R (quadSlot F (a,b))|≤δ
    rw [one,base,fac];simpa only [V₂,sc,ravg,scatterTest,correl] using lo (Sum.inr (a,b))
  · obtain ⟨v,rfl⟩:=cubic_presentation F i e
    have one:=congrArg (fun Y:QuarticData p=>Y.2.2.1 v) g
    have base:=congrArg (fun Y:QuarticData p=>Y.2.2.1 v) ag
    change S (packedSlot F _ _ v)=V₃ h x (v 0) (v 1) (v 2) at one
    change R (packedSlot F _ _ v)=0 at base
    rw [one,base,sub_zero];exact t3 ..
  · obtain ⟨v,rfl⟩:=quartic_presentation F i e
    have one:=congrArg (fun Y:QuarticData p=>Y.2.2.2 v) g
    have base:=congrArg (fun Y:QuarticData p=>Y.2.2.2 v) ag
    change S (packedSlot F _ _ v)=V₄ h x (v 0) (v 1) (v 2) (v 3) at one
    change R (packedSlot F _ _ v)=0 at base
    rw [one,base,sub_zero];exact t4 ..

theorem packed_anchor_localization {p k}[NeZero p](F:Frame p k 4){ε D:ℝ}(ep:0<ε)(dp:0<D):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
    (∀ᵐy ∂(P:Measure (Vec p)),‖y‖≤D*sqrt n)→∀A:Mat p,A*A.transpose=correl P→∃Z:Set (Rows n p),
    (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real Z≤C*(1+M)/(n:ℝ)^2 ∧
    ∀x∉Z,‖fittedState F (sqrt (n:ℝ))⁻¹ x-packedScatter F (A*A.transpose)‖<ε:=by
  let t:=1+sqrt (k:ℝ);have tp:0<t:=by dsimp [t];positivity
  obtain ⟨C,cp,use⟩:=sixth_full_mark_event (p:=p) dp (div_pos ep tp)
  refine ⟨C,cp,?_⟩
  intro n _ P M mp std mom cap A fac
  obtain ⟨Z,zb,good⟩:=use n P mp std mom cap
  refine ⟨Z,zb,?_⟩;intro x hx
  have ⟨l,c,q⟩:=good x hx
  have sc:((sqrt (n:ℝ))⁻¹)^2=(n:ℝ)⁻¹:=by rw [inv_pow,sq_sqrt (Nat.cast_nonneg n)]
  apply (packed_sample_close F P A std fac x sc (div_pos ep tp).le l c q).trans_lt
  rw [mul_div_assoc',div_lt_iff₀ tp];dsimp [t];linarith only [ep]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.packed_anchor_localization
