import EmpiricalDensityLaw
open MeasureTheory Real Set Finset
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
variable {Ω:Type*}[MeasurableSpace Ω]

/-- A coupling of all coordinates controls acceptance without requiring regularity
of the unsmoothed law, including its mass on the faces. The strips contain a lower
open face so their probabilities are differences of inclusive cdf values. -/
theorem simultaneous_bracket {J:Type*}[Fintype J](μ:Measure Ω)[IsProbabilityMeasure μ]
    (X Y:J→Ω→ℝ)(c:J→ℝ)(my:∀j,Measurable (Y j))(B:Set Ω)(w K:ℝ)(wp:0<w)(kp:0≤K)
    (couple:∀z,z∉B→∀j,|X j z-Y j z|≤w)
    (regular:∀j (s t:ℝ),|μ.real {z|Y j z≤s}-μ.real {z|Y j z≤t}|≤K*|s-t|):
    |μ.real {z|∀j,X j z≤c j}-μ.real {z|∀j,Y j z≤c j}|≤μ.real B+(Fintype.card J:ℝ)*(3*K*w):=by
  classical
  let U:={z|∀j,X j z≤c j}
  let V:={z|∀j,Y j z≤c j}
  let S:=fun j=>({z|Y j z≤c j+w}\{z|Y j z≤c j-2*w})
  have emb {z:Ω}(ok:z∉B)(bad:(z∈U∧z∉V) ∨ (z∈V∧z∉U)):z∈⋃j,S j:=by
    rw [mem_iUnion];rcases bad with ⟨ux,vy⟩|⟨vy,ux⟩
    · change ¬∀j,Y j z≤c j at vy
      push_neg at vy;obtain ⟨j,jy⟩:=vy;refine ⟨j,?_,?_⟩
      · have hj:=ux j
        have e:=abs_le.mp (couple z ok j);change Y j z≤c j+w;linarith
      · change ¬ Y j z≤c j-2*w;linarith
    · change ¬∀j,X j z≤c j at ux
      push_neg at ux;obtain ⟨j,jx⟩:=ux;refine ⟨j,?_,?_⟩
      · have hj:=vy j;change Y j z≤c j+w;linarith
      · have e:=abs_le.mp (couple z ok j);change ¬ Y j z≤c j-2*w;linarith
  let E:=B∪⋃j,S j
  have inc1:U⊆V∪E:=by
    intro z hz
    by_cases h:z∈V
    · exact Or.inl h
    by_cases a:z∈B
    · exact Or.inr (Or.inl a)
    exact Or.inr (Or.inr (emb a (Or.inl ⟨hz,h⟩)))
  have inc2:V⊆U∪E:=by
    intro z hz
    by_cases h:z∈U
    · exact Or.inl h
    by_cases a:z∈B
    · exact Or.inr (Or.inl a)
    exact Or.inr (Or.inr (emb a (Or.inr ⟨hz,h⟩)))
  have rj(j:J):μ.real (S j)≤3*K*w:=by
    have incl:{z|Y j z≤c j-2*w}⊆{z|Y j z≤c j+w}:=by intro z hz;change Y j z≤_ at hz ⊢;linarith
    have sm:=measurableSet_le (my j) (measurable_const (a:=c j-2*w))
    rw [show S j=_ from rfl,measureReal_diff incl sm]
    have a:=regular j (c j+w) (c j-2*w);rw [abs_of_nonneg (by linarith : 0≤c j+w-(c j-2*w))] at a
    linarith [le_abs_self (μ.real {z|Y j z≤c j+w}-μ.real {z|Y j z≤c j-2*w})]
  have e:μ.real E≤μ.real B+(Fintype.card J:ℝ)*(3*K*w):=by
    apply (measureReal_union_le B _).trans;apply add_le_add_left
    apply (measureReal_iUnion_fintype_le S).trans
    calc _≤∑_j:J,3*K*w:=sum_le_sum (fun j _=>rj j)
         _=_:=by simp
  have h1:μ.real U≤μ.real V+μ.real E:=(measureReal_mono inc1).trans (measureReal_union_le ..)
  have h2:μ.real V≤μ.real U+μ.real E:=(measureReal_mono inc2).trans (measureReal_union_le ..)
  change |μ.real U-μ.real V|≤_;exact abs_le.mpr ⟨by linarith,by linarith⟩
end SelfNormalized.EmpiricalOrdinary.AnyBand
