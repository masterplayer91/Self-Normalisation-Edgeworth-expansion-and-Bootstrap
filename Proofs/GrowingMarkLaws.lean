import GrowingMarkResponse
noncomputable section
namespace SelfNormalized.GrowingMarkLaws
open MeasureTheory Real Set
open MomentSeparation SharpSeparation SharpArbitraryMarks Specification Experiments MomentJets
open FractionalClass
open scoped ENNReal
local instance (s : ℕ) : MeasurableSpace (Option (Fin s)) := ⊤
local instance (s : ℕ) : DiscreteMeasurableSpace (Option (Fin s)) := ⟨fun _ => trivial⟩

/-- Construction at the physical amplitude A and mixing probability r.
The variance budget and moment budget are imposed before choosing dimension. -/
theorem admissible_pair (s : ℕ) (hs : 2 ≤ s) {q : ℝ} (hq : 2 < q) :
    ∃ (a : Option (Fin (s+1)) → ℝ) (U V : Weights (Option (Fin (s+1)))) (M : ℝ),
    average U (growingResponse ∘ a) ≠ average V (growingResponse ∘ a) ∧
    ∀ p : ℕ, ∀ r A : ℝ, ∀ (r0 : 0≤r) (r1 : r≤1/2),
      r*|A|^q=1/2 → r*A^2*average U (fun j => (a j)^2)≤1 →
      let σ:=actualScale U a r A
      let P:=scaledRow p U a r A σ r0 (by linarith)
      let Q:=scaledRow p V a r A σ r0 (by linarith)
      agreement (s+1) P Q ∧
        ∀ R∈({P,Q}:Set (RowLaw p)),hasSmoothSymmetricMarginals R ∧
          standardRows R ∧ spectralBounds R 1 1 ∧ momentBound R q M ∧
          projectedGap R p 1 (exp (-(1/48:ℝ))) := by
  classical
  obtain ⟨M,a,U,V,bd,_,eqs,z⟩:=growing_witness s
  simp only [integral_atomLaw] at eqs z
  refine ⟨a,U,V,(2:ℝ)^q*(gaussianAbsolute q+(1/2)*M^q),z,?_⟩
  intro p r A r0 r1 budget radius σ P Q
  have ru:r≤1:=by linarith
  have eq2:average U (fun j=>(a j)^2)=average V (fun j=>(a j)^2):=by
    simpa using eqs 1 (by omega)
  have same:actualScale V a r A=σ:=by dsimp [σ,actualScale];rw [eq2]
  have geom : ∀ (W:Weights (Option (Fin (s+1)))), actualScale W a r A=σ →
    let R:=scaledRow p W a r A σ r0 ru
    hasSmoothSymmetricMarginals R ∧ standardRows R ∧ spectralBounds R 1 1 ∧
      momentBound R q ((2:ℝ)^q*(gaussianAbsolute q+(1/2)*M^q)) ∧
      projectedGap R p 1 (exp (-(1/48:ℝ))) := by
    intro W hW R
    have lo:=actualScale_lower W a r0 A
    rw [hW] at lo
    have sq:σ^2≤2:=by dsimp only [σ];rw [actualScale_sq U a r0 A];linarith
    obtain ⟨f,hf,he,hm⟩:=ArbitraryDensity.smooth_even_witness W a (A:=A) r0 ru (lt_of_lt_of_le zero_lt_one lo)
    have smooth:hasSmoothSymmetricMarginals R:=by
      refine ⟨f,hf,he,?_⟩
      change Measure.pi (fun _:Fin p=>scaled W a r A σ)=_
      rw [hm]
    obtain ⟨st,_,sp⟩:=exact_correlation (p:=p) W a r0 ru A
    rw [hW] at st sp
    have mo:=polynomial_class (p:=p) W a (A:=A) r0 ru (by linarith : 0<q) lo
      (fun j=>by simpa [abs_of_nonneg (bd j).1] using (bd j).2 : ∀j,|a j|≤M)
    rw [budget] at mo
    exact ⟨smooth,st,sp,mo,arbitrary_projected_gap W a r0 r1 A σ (by nlinarith) sq⟩
  constructor
  · exact product_scaled_agreement U V a eqs (by omega) r0 ru P Q rfl rfl
  · intro R mem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with rfl|rfl
    · exact geom U rfl
    · exact geom V same
end SelfNormalized.GrowingMarkLaws
#print axioms SelfNormalized.GrowingMarkLaws.admissible_pair
