import RootSplit
import PhysicalTail
open MeasureTheory Set Real
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.PhysicalTail
open ScalarMarked

def splitRows {Ω:Type*} {k l:ℕ} (y:Fin (k+l)→Ω) : (Fin k→Ω)×(Fin l→Ω) :=
  (fun i=>y (Fin.castAdd l i),fun j=>y (Fin.natAdd k j))

theorem splitRows_measure {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ] (k l:ℕ) :
    MeasurePreserving (splitRows (Ω:=Ω) (k:=k) (l:=l)) (array μ (k+l)) ((array μ k).prod (array μ l)) := by
  exact IidTilt.split_halves μ k l

def armed {Ω:Type*} {k l:ℕ} (f g:Ω→ℝ) (t:ℝ) : Set ((Fin k→Ω)×(Fin l→Ω)) :=
  {z| 0≤|rowsum g z.1| ∧ t-t*|rowsum g z.1|≤rowsum f z.1+rowsum f z.2}

private theorem armed_meas {Ω:Type*} [MeasurableSpace Ω] {k l:ℕ} (f g:Ω→ℝ) (fm:Measurable f) (gm:Measurable g) (t:ℝ) :
  MeasurableSet (armed (k:=k) (l:=l) f g t) := by
  have M (m:ℕ) (F:Ω→ℝ) (mf:Measurable F):Measurable (rowsum (m:=m) F):=Finset.measurable_sum _ fun i _=>mf.comp (measurable_pi_apply i)
  unfold armed
  exact (measurableSet_le measurable_const ((M k g gm).abs.comp measurable_fst)).inter
    (measurableSet_le (measurable_const.sub (measurable_const.mul ((M k g gm).abs.comp measurable_fst)))
      (((M k f fm).comp measurable_fst).add ((M l f fm).comp measurable_snd)))

/-- The weak full-sample self-normalized tail, with any measurable row truncation, is
bounded by the two original marked-half probabilities estimated in one_half. -/
theorem two_halves {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (u:Ω→ℝ) (um:Measurable u) (k l:ℕ) {t:ℝ} (tp:0<t) (np:0<k+l) :
    let h:=(sqrt ((k:ℝ)+l))⁻¹
    let f:=fun y=>h*u y-h^2*t/2*((u y)^2-1)
    let g:=fun y=>h^2*((u y)^2-1)
    (array μ (k+l)).real {y|t≤Deletion.root (fun i=>u (y i))} ≤
      ((array μ k).prod (array μ l)).real (armed f g t)+((array μ l).prod (array μ k)).real (armed f g t) := by
  intro h f g
  have fm : Measurable f := by dsimp [f];fun_prop
  have gm : Measurable g := by dsimp [g];fun_prop
  let A:=armed (k:=k) (l:=l) f g t
  let B:=armed (k:=l) (l:=k) f g t
  let S:=splitRows (Ω:=Ω) (k:=k) (l:=l)
  letI : IsProbabilityMeasure (array μ (k+l)) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array μ k) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array μ l) := Measure.pi.instIsProbabilityMeasure _
  let Q:=array μ (k+l)
  have sub : {y:Fin (k+l)→Ω| t≤Deletion.root (fun i=>u (y i))} ⊆ (S ⁻¹' A)∪((Prod.swap ∘ S) ⁻¹' B) := by
    intro y hy
    change t≤(∑ i,u (y i))/sqrt (∑ i,(u (y i))^2) at hy
    rw [Fin.sum_univ_add (fun i=>u (y i)),Fin.sum_univ_add (fun i=>(u (y i))^2)] at hy
    have N:=root_split u (S y).1 (S y).2 tp np hy
    change (t-t*|rowsum g (S y).1|≤rowsum f (S y).1+rowsum f (S y).2) ∨
      (t-t*|rowsum g (S y).2|≤rowsum f (S y).1+rowsum f (S y).2) at N
    rcases N with L|R
    · exact Or.inl ⟨abs_nonneg _,L⟩
    · exact Or.inr ⟨abs_nonneg _,by simpa [add_comm] using R⟩
  have pa:=splitRows_measure μ k l
  have pb:MeasurePreserving (Prod.swap ∘ S) Q ((array μ l).prod (array μ k)) := Measure.measurePreserving_swap.comp pa
  exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans_eq (congrArg₂ (·+·)
    (pa.measureReal_preimage (armed_meas f g fm gm t).nullMeasurableSet) (pb.measureReal_preimage (armed_meas f g fm gm t).nullMeasurableSet)))
end SelfNormalized.PhysicalTail
end
