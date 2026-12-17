import CenteredLiftReservoir
import TrueReservoirCount
import PrimitiveRankJump
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification PolynomialBandShift PolynomialJitter EmpiricalFrequency TrueBoundedComponent EmpiricalTwoBands EmpiricalTube EmpiricalOrdinary
variable {p k d:ℕ}
def available {N:ℕ}[NeZero N](F:Frame p k d)(x:Rows N p)(K W B b R ρ α:ℝ):Prop:=
  (∀l:ℕ,(Measure.pi (fun _:Fin l=>indexLaw N)).real {σ:Fin l→Fin N|(countM (sampleMask (fun _=>keptIndices K x) σ):ℝ)≤α*l/4}≤exp (-(α*l)/4)) ∧
  ∀m:V p,‖m‖≤W→let μ:=centeredLiftLaw F (keptRows K x m)
  (∀ᵐ z ∂μ,∀i,|z i|≤B) ∧ (∀i,∫z,z i ∂μ=0) ∧
  (∀w:EV k,b≤‖w‖→‖w‖≤R→‖charFun μ w‖≤ρ)

/-- Uniform two-generation availability of actual bounded, centered retained
rows. The original manuscript Cramér condition and marginal moment determine
the constants before n and before either parent law. Finite bands can grow as
arbitrary fixed polynomials. -/
theorem primitive_reservoir [NeZero k](F:Frame p k d){q M b ρ e W:ℝ}
    (qp:0<q)(mp:0≤M)(bp:0<b)(rp:0≤ρ)(ep:0<e)(small:ρ+14*e<1):
    ∃K C L B:ℝ,0<K ∧ 1≤C ∧ 0<L ∧ 0≤B ∧
    ∀(n:ℕ)[NeZero n](P:RowLaw p),momentBound P q M→liftGap P d b ρ→∀R:ℝ,0≤R→
    ∃E:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (V p)))).real E≤budget n k L R e ∧
    ∀x:Rows n p,x∉E→
      available F x K W B (sqrt k*(C*b)) (R/C) (ρ+14*e) (1-3*e) ∧
      ∃E':Set (Fin n→Fin n),(EmpiricalProbability.resamplingLaw n).real E' ≤ budget n k L R e ∧
      ∀σ:Fin n→Fin n,σ∉E'→available F (fun i=>x (σ i)) K W B (sqrt k*(C*b)) (R/C) (ρ+14*e) (1-3*e):=by
  obtain ⟨K,Kp,tail⟩:=flag_uniform (p:=p) qp mp ep
  have e3:3*e<1:=by linarith
  obtain ⟨C,L,C1,Lp,g⟩:=uniform_component (Ω:=V p) F K W b ρ e Kp.le ep e3
  obtain ⟨B,B0,center⟩:=uniform_retained_centered_lift F K W
  refine ⟨K,C,L,B,Kp,C1,Lp,B0,?_⟩
  intro n _ P mom gap R Rp
  haveI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  obtain ⟨E,sz,ev⟩:=g (P:Measure (V p)) id measurable_id (tail P mom) n R Rp (fun t ht=>liftGap_frame F P bp.le gap t ht.1)
  refine ⟨E,sz,?_⟩
  intro x hx
  obtain ⟨fst,E',sz',snd⟩:=ev x hx
  have make (z:Rows n p)(G:goodSample F K W (C*b) (R/C) (ρ+14*e) (3*e) z):
      available F z K W B (sqrt k*(C*b)) (R/C) (ρ+14*e) (1-3*e):=
    ⟨fun l=>empirical_count_good (l:=l) K z G.1.le,fun m hm=>center n z m G e3.le hm⟩
  change goodSample F K W (C*b) (R/C) (ρ+9*e) (2*e) x at fst
  refine ⟨make x ⟨fst.1.trans (by linarith),fun m hm t ht=>(fst.2 m hm t ht).trans (by linarith)⟩,E',?_,fun σ hσ=>make _ (snd σ hσ)⟩
  rw [←label_product];exact sz'

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.primitive_reservoir
