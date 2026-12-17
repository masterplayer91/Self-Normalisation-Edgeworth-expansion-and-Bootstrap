import PhysicalArray

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.OperatorCylinder
open ProjectionDisk Specification

noncomputable instance momentFiberFintype (d:ℕ) : Fintype (rowDegree d) := Fintype.ofFinite _
abbrev MomentIndex (m:ℕ) (ι κ:Type*) := (d:Fin (m+1)) × (h:rowDegree d.val) × ((Fin h.val.1→ι)×(Fin h.val.2→κ))

def literalTerms {p m:ℕ} {Ω ι κ:Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ:Measure Ω) (U:ι→Ω→ℝ) (V:κ→Ω→ℝ) (u:ι→List (Slot p)) (v:κ→List (Slot p)) : Terms p :=
    realTerms (fun e:MomentIndex m ι κ=>sampleArrayCoef μ U V e.2.2)
      (fun e=>sampleArrayWord u v e.2.2)

/-- Gaussian symbol for the literal sample Taylor jet of bounded real atom
arrays. Each mixed moment and coordinate word on the Gaussian side is
computed by literalTerms. The theorem imposes no identification hypothesis
on the polynomial on either side. -/
theorem literal_sample_symbol {p m:ℕ} {Ω ι κ:Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ:Measure Ω) [IsFiniteMeasure μ] (U:ι→Ω→ℝ) (V:κ→Ω→ℝ) (u:ι→List (Slot p)) (v:κ→List (Slot p))
    (hu:∀i,Measurable (U i)) (hv:∀i,Measurable (V i)) (K:ℝ) (hk:0≤K)
    (bu:∀i x,‖U i x‖≤K) (bv:∀i x,‖V i x‖≤K)
    (wu:∀i,(scatterWord (u i)).length≤1) (wv:∀i,(scatterWord (v i)).length≤2)
    (A:Matrix (Fin p) (Fin p) ℝ) (s t:Vec p) (z:Plane p) {δ:ℝ≥0} (hδ:0<δ) (h1:(δ:ℝ)<1) :
    let c:Plane p := fun i=>((s i*t i:ℝ):ℂ)*z i
    orthantJetSymbol A s t (literalTerms (m:=m) μ U V u v) z = symbolGen A z *
      sourceMarkSum (fun src=>∑d∈Finset.range (m+1),markedRowCoefficient μ
        (powerTerm U u z (fun i=>src i-c i/2)) (powerTerm V v z (fun i=>src i-c i/2)) d)
        m (curvatureMultiCoeff c δ) := by
  intro c
  have cap (e:MomentIndex m ι κ): (scatterWord (sampleArrayWord u v e.2.2)).length≤m := by
    let a:=e.2.1.1.1
    let b:=e.2.1.1.2
    have h : a+2*b=e.1.val :=e.2.1.2
    have e1 : (scatterWord (familyWord (fun j=>u (e.2.2.1 j)))).length≤a := by
      rw [familyWord_scatter];simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
        (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>wu (e.2.2.1 j)))
    have e2 : (scatterWord (familyWord (fun j=>v (e.2.2.2 j)))).length≤b*2 := by
      rw [familyWord_scatter];simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
        (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>wv (e.2.2.2 j)))
    rw [sampleArrayWord,show ∀a b:List (Slot p),scatterWord (a++b)=scatterWord a++scatterWord b by
       intro a b;simp [scatterWord],List.length_append]
    have:=e.1.isLt
    omega
  rw [literalTerms,finite_array_orthant A s t z _ _ hδ h1 cap]
  congr 2
  funext src
  rw [Finset.sum_range]
  simp only [Fintype.sum_sigma]
  apply Finset.sum_congr rfl;intro d _
  symm
  change (∑' h:rowDegree d.val,_) = _
  rw [tsum_fintype]
  apply Finset.sum_congr rfl;intro h _
  exact sample_array_expansion μ U V u v hu hv K hk bu bv _ _
end SelfNormalized.OperatorCylinder
