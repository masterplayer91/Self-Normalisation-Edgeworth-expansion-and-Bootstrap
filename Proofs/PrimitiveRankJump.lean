import InheritedJump
import UniformComponent
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalTube
open Experiments Specification EmpiricalCalibration PolynomialBandShift PolynomialJitter EmpiricalFrequency TrueBoundedComponent EmpiricalTwoBands
private theorem large_row {n p:ℕ}(P:RowLaw p){q M A:ℝ}(mom:momentBound P q M)(q0:0≤q)(ap:0<A):
    (Measure.pi (fun _:Fin n=>(P:Measure (V p)))).real {x:Rows n p| ∃i,A<‖x i‖} ≤n*(p*(M/A^q)):=by
  haveI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  let S:={z:V p|A<‖z‖}
  have ms:MeasurableSet S:=measurableSet_lt measurable_const measurable_id.norm
  have f: flag (p:=p) A=S.indicator (fun _=>1):=by ext z;simp [flag,S,Set.indicator]
  have tail:=flag_expect P mom q0 ap
  rw [f,show (fun _:V p=>(1:ℝ))=1 by rfl,integral_indicator_one ms] at tail
  let L:=Measure.pi fun _:Fin n=>(P:Measure (V p))
  have one(i:Fin n): L.real {x:Rows n p|A<‖x i‖}≤p*(M/A^q):=by
    have mp:=EmpiricalMoments.projection_preserves (P:Measure (V p)) i
    exact (congrArg ENNReal.toReal (mp.measure_preimage ms.nullMeasurableSet)).le.trans tail
  rw [show {x:Rows n p|∃i,A<‖x i‖}=⋃i,{x:Rows n p|A<‖x i‖} by ext;simp]
  apply (measureReal_iUnion_fintype_le _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using (sum_le_sum (s:=univ) (fun i _=>one i))

/-- Uniform constants, the original polynomial moment and exact manuscript
Cramér condition, the true original and next-generation sampling laws, and
finite-sample bounds for both kinds of maximum. A is a bound on the original
rows and h is the spacing of the covering of the self-normalized face. -/
theorem primitive_two_rank_jumps (p d:ℕ)[NeZero p](hd:2≤d){q M b ρ e:ℝ}
    (qp:0<q)(mp:0≤M)(bp:0<b)(r0:0≤ρ)(ep:0<e)(r1:ρ+17*e<1):
    ∃(k:ℕ)(C L:ℝ),1≤C ∧ 0<L ∧
    ∀(n:ℕ)[NeZero n](P:RowLaw p),momentBound P q M→liftGap P d b ρ→
    ∀(A h D R:ℝ),1≤A→0<h→h≤1→ 2*((1+2*A)*(2*(C*b)))≤D→(1+2*A)*D≤R/C→1≤3*(2*A)*h*D→
    ∃E:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (V p)))).real E≤budget n k L R e+n*(p*(M/A^q)) ∧
      ∀x:Rows n p,x∉E →
      (∀s:Target,jump s x ≤ profile n p ((1+2*A)*(2*(C*b))) (ρ+17*e) (2*A) h) ∧
      ∃E':Set (Fin n→Fin n),(EmpiricalProbability.resamplingLaw n).real E' ≤ budget n k L R e ∧
      ∀σ:Fin n→Fin n,σ∉E'→∀s:Target,jump s (selected x σ) ≤ profile n p ((1+2*A)*(2*(C*b))) (ρ+17*e) (2*A) h:=by
  obtain ⟨k,⟨F⟩⟩:=frame_exists p d
  obtain ⟨K,K0,tail⟩:=flag_uniform (p:=p) qp mp ep
  have e3:3*e<1:=by linarith
  obtain ⟨C,L,C1,Lp,ga⟩:=uniform_component (Ω:=V p) F K 0 b ρ e K0.le ep e3
  refine ⟨k,C,L,C1,Lp,?_⟩
  intro n inn P mom gap A h D R A1 hp hs Dl Dh cut
  haveI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  have cp:0<C:=by linarith
  have Ap:0<A:=by linarith
  have Dp:0<D:=(by positivity : 0<2*((1+2*A)*(2*(C*b)))).trans_le Dl
  have R0:0≤R:=by
    have l:0<(1+2*A)*D:=by positivity
    have pos:0<R/C:=l.trans_le Dh
    by_contra! neg;exact (not_le_of_gt pos) (div_nonpos_of_nonpos_of_nonneg neg.le cp.le)
  obtain ⟨E,size,g⟩:=ga (P:Measure (V p)) id measurable_id (tail P mom) n R R0 (fun t ht=>liftGap_frame F P bp.le gap t ht.1)
  let B:={x:Rows n p|∃i,A<‖x i‖}
  refine ⟨E∪B,(measureReal_union_le _ _).trans (add_le_add size (large_row P mom qp.le Ap)),?_⟩
  intro x outside
  have bound:∀i,‖x i‖≤A:=fun i=>le_of_not_gt (fun hi=>outside (Or.inr ⟨i,hi⟩))
  obtain ⟨g1,E',mass,g2⟩:=g x (fun he=>outside (Or.inl he))
  constructor
  · intro s
    exact good_jump F hd x x s g1 (by linarith) le_rfl (mul_pos cp bp) (by linarith) (by linarith) r1 rfl A1 bound Dl Dh hp hs cut
  · refine ⟨E',?_,?_⟩
    · rw [←label_product];exact mass
    · intro σ ok s
      exact good_jump F hd (selected x σ) (fun i=>x (σ i)) s (g2 σ ok) e3.le le_rfl (mul_pos cp bp)
        (by linarith) (by linarith) r1 (recentered_same x σ) A1 (fun i=>bound (σ i)) Dl Dh hp hs cut

end SelfNormalized.EmpiricalTube
#print axioms SelfNormalized.EmpiricalTube.primitive_two_rank_jumps
