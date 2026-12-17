import AdaptiveCrossing
open MeasureTheory Real Set
open scoped ENNReal BigOperators symmDiff
noncomputable section
namespace SelfNormalized.AdaptiveMarks
open ScalarMarked PhysicalTail
set_option maxHeartbeats 500000
def stripEvent {Ω:Type*} {k l:ℕ} (f g:Ω→ℝ) (x:ℝ):Set ((Fin k→Ω)×(Fin l→Ω)):=
  {z|strip x (rowsum g z.1) (rowsum f z.1+rowsum f z.2)}

private theorem measurable_strip {Ω:Type*} [MeasurableSpace Ω] {k l:ℕ} {f g:Ω→ℝ}
    (fm:Measurable f) (gm:Measurable g) (x:ℝ):MeasurableSet (stripEvent (k:=k) (l:=l) f g x):=by
  have rm {i} (u:Ω→ℝ) (um:Measurable u):Measurable (rowsum (m:=i) u):=Finset.measurable_sum _ fun j _=>um.comp (measurable_pi_apply j)
  have B:=((rm (i:=k) f fm).comp (measurable_fst (β:=Fin l→Ω))).add ((rm f fm).comp measurable_snd)
  have V:Measurable (fun z:(Fin k→Ω)×(Fin l→Ω)=>rowsum g z.1):=(rm g gm).comp measurable_fst
  exact (measurableSet_le (measurable_const.sub (measurable_const.mul (V.pow_const 2))) B).inter
    ((measurableSet_le (measurable_const.sub (measurable_const.mul V.abs)) B).inter (measurableSet_le B measurable_const))

theorem tangent_split {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (u:Ω→ℝ) (um:Measurable u) (weak:Bool) (k l:ℕ) {x r:ℝ} (xn:0≤x)
    (rp:0<r) (eqr:((k+l:ℕ):ℝ)*r^2=1):
    let f:=fun z=>r*u z-r^2*x/2*((u z)^2-1)
    let g:=fun z=>r^2*((u z)^2-1)
    (array μ (k+l)).real
      ({y|exceed weak x (Deletion.root (fun i=>u (y i)))} ∆ {y|exceed weak x (rowsum f y)}) ≤
      ((array μ k).prod (array μ l)).real (stripEvent f g x)+
        ((array μ l).prod (array μ k)).real (stripEvent f g x):=by
  intro f g
  let S:=splitRows (Ω:=Ω) (k:=k) (l:=l)
  let A:=stripEvent (k:=k) (l:=l) f g x
  let B:=stripEvent (k:=l) (l:=k) f g x
  let Q:=array μ (k+l)
  letI : IsProbabilityMeasure Q:=Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array μ k):=Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array μ l):=Measure.pi.instIsProbabilityMeasure _
  have fm:Measurable f:=by dsimp [f];fun_prop
  have gm:Measurable g:=by dsimp [g];fun_prop
  have sub:({y|exceed weak x (Deletion.root (fun i=>u (y i)))} ∆ {y|exceed weak x (rowsum f y)})⊆
    (S ⁻¹' A) ∪ ((Prod.swap ∘ S) ⁻¹' B):=by
    intro y hy
    have sf (F:Ω→ℝ):rowsum F y=rowsum F (S y).1+rowsum F (S y).2:=Fin.sum_univ_add _
    let V:=rowsum g y
    let E:=rowsum (fun z=>(u z)^2) y
    let Z:=r*rowsum u y
    have gs:V=r^2*(E-((k+l:ℕ):ℝ)):=by dsimp only [V,g,rowsum,E];rw [←Finset.mul_sum,Finset.sum_sub_distrib];simp
    have idv:1+V=r^2*E:=by rw [gs];nlinarith only [eqr]
    have ep:0≤E:=Finset.sum_nonneg fun i _=>sq_nonneg _
    have vp:-1≤V:=by linarith [mul_nonneg (sq_nonneg r) ep]
    have sv:sqrt (1+V)=r*sqrt E:=by rw [idv,sqrt_mul (sq_nonneg r),sqrt_sq rp.le]
    have empty:sqrt (1+V)=0 → Z=0:=by
      rw [sv];intro e0
      have E0:E=0:=(Real.sqrt_eq_zero ep).mp ((mul_eq_zero.mp e0).resolve_left rp.ne')
      have hz (i:Fin (k+l)): (u (y i))^2=0:= (Finset.sum_eq_zero_iff_of_nonneg (fun (j:Fin (k+l)) _=>sq_nonneg (u (y j)))).mp E0 i (Finset.mem_univ i)
      have uz (i:Fin (k+l)):u (y i)=0:=by nlinarith [hz i]
      simp [Z,rowsum,uz]
    have exactR:Deletion.root (fun i=>u (y i))=Z/sqrt (1+V):=by
      change (rowsum u y)/(sqrt E)=r*(rowsum u y)/sqrt (1+V)
      rw [sv,mul_div_mul_left _ _ rp.ne']
    have tangent:rowsum f y=Z-x*V/2:=by
      dsimp only [f,rowsum,Z,V,g];rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum];ring
    have tests:¬(exceed weak x (Z/sqrt (1+V)) ↔ exceed weak x (Z-x*V/2)):=by
      rw [←exactR,←tangent]
      rcases hy with ⟨lh,rh⟩|⟨rh,lh⟩
      · exact fun i=>rh (i.mp lh)
      · exact fun i=>lh (i.mpr rh)
    have split:V=rowsum g (S y).1+rowsum g (S y).2:=sf g
    have z:=tangent_cross xn (split ▸ vp) (split ▸ empty) weak (split ▸ tests)
    rw [←split,←tangent,sf f] at z
    rcases z with lh|rh
    · exact Or.inl lh
    · exact Or.inr (by change strip x (rowsum g (S y).2) (rowsum f (S y).2+rowsum f (S y).1);rw [add_comm];exact rh)
  have pa:=splitRows_measure μ k l
  have pb:MeasurePreserving (Prod.swap ∘ S) Q ((array μ l).prod (array μ k)):=Measure.measurePreserving_swap.comp pa
  exact (measureReal_mono (μ:=Q) sub).trans ((measureReal_union_le ..).trans_eq (congrArg₂ (·+·)
    (pa.measureReal_preimage (measurable_strip fm gm x).nullMeasurableSet) (pb.measureReal_preimage (measurable_strip fm gm x).nullMeasurableSet)))
end SelfNormalized.AdaptiveMarks
end
