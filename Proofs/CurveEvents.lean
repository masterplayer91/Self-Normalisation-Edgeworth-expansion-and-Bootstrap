import PopulationMark
open MeasureTheory Set Real
open scoped BigOperators ENNReal symmDiff
noncomputable section
namespace SelfNormalized.PhysicalTail
open ScalarMarked FaceDeletion EndpointVariance PopulationAssembly

def curve {Ω:Type*} {n:ℕ} (u:Ω→ℝ) (cap:ℝ→ℝ) (y:Fin n→Ω) :=
  let h:=(sqrt n)⁻¹
  let V:=rowsum (fun z=>h^2*((u z)^2-1)) y
  h*rowsum u y/(1+V/2+cap V)

def exceed (weak:Bool) (t a:ℝ):Prop:=if weak then t≤a else t<a

theorem curve_coordinate {p n:ℕ} (τ:ℝ) (cap:ℝ→ℝ) (X:Experiments.Rows n p) (j:Fin p):
    modifiedStatistic τ cap X j=curve (fun z:Specification.Vec p=>truncate τ (z j)) cap X := by
  dsimp only [modifiedStatistic,curve,rowsum]
  rw [←Finset.mul_sum,inv_pow,sq_sqrt (Nat.cast_nonneg n),inv_mul_eq_div,inv_mul_eq_div]
  rfl

theorem curve_reflect {Ω:Type*} {n:ℕ} (u:Ω→ℝ) (cap:ℝ→ℝ) (y:Fin n→Ω):
  curve (fun z=> -u z) cap y= -(curve u cap y) := by
  simp only [curve,rowsum,neg_sq,Finset.sum_neg_distrib,mul_neg,neg_div]

private theorem marked_meas {Ω:Type*} [MeasurableSpace Ω] {k l:ℕ} {f g:Ω→ℝ} (fm:Measurable f) (gm:Measurable g) (t b:ℝ):
   MeasurableSet (marked (k:=k) (l:=l) f g t b) := by
  have M (m:ℕ) (F:Ω→ℝ) (mf:Measurable F):Measurable (rowsum (m:=m) F):=Finset.measurable_sum _ fun i _=>mf.comp (measurable_pi_apply i)
  unfold marked
  exact (measurableSet_le measurable_const ((M k g gm).abs.comp measurable_fst)).inter
    (measurableSet_le (measurable_const.sub (measurable_const.mul ((M k g gm).abs.comp measurable_fst)))
      (((M k f fm).comp measurable_fst).add ((M l f fm).comp measurable_snd)))

/-- For an actual curved denominator disagreement (both endpoint conventions) on one
iid sample, assign the square mark to a half and recover the precise sampling laws for both assignments. -/
theorem curve_split {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ] (u:Ω→ℝ) (um:Measurable u)
    (χ:ℝ→ℝ) (weak:Bool) (k l:ℕ) {t b:ℝ} (tn:0≤t) (bn:0≤b) (np:0<k+l)
    (c0:∀v,0≤χ v) (c1:∀v,χ v≤1) (keep:∀v,|v|≤b → χ v=1) :
    let h:=(sqrt ((k+l:ℕ):ℝ))⁻¹
    let f:=fun z=>h*u z-h^2*t/2*((u z)^2-1)
    let g:=fun z=>h^2*((u z)^2-1)
    (array μ (k+l)).real ({y|exceed weak t (curve u CapFourier.root0 y)} ∆
      {y|exceed weak t (curve u (fun v=>χ v*CapFourier.root0 v) y)}) ≤
    ((array μ k).prod (array μ l)).real (marked f g t (b/2))+
      ((array μ l).prod (array μ k)).real (marked f g t (b/2)) := by
  intro h f g
  let S:=splitRows (Ω:=Ω) (k:=k) (l:=l)
  let A:=marked (k:=k) (l:=l) f g t (b/2)
  let B:=marked (k:=l) (l:=k) f g t (b/2)
  let Q:=array μ (k+l)
  have rn:0<((k+l:ℕ):ℝ):=by exact_mod_cast np
  have h0:0<h:=inv_pos.mpr (sqrt_pos.mpr rn)
  have hn:h^2*((k+l:ℕ):ℝ)=1:=by dsimp [h];rw [inv_pow,sq_sqrt rn.le,inv_mul_cancel₀ rn.ne']
  letI : IsProbabilityMeasure Q := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array μ k) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array μ l) := Measure.pi.instIsProbabilityMeasure _
  have fm:Measurable f:=by dsimp [f];fun_prop
  have gm:Measurable g:=by dsimp [g];fun_prop
  have sub : ({y|exceed weak t (curve u CapFourier.root0 y)} ∆ {y|exceed weak t (curve u (fun v=>χ v*CapFourier.root0 v) y)}) ⊆
      (S ⁻¹' A) ∪ ((Prod.swap ∘ S) ⁻¹' B) := by
    intro y hy
    have splitF (F:Ω→ℝ):rowsum F y=rowsum F (S y).1+rowsum F (S y).2 := Fin.sum_univ_add _
    let V:=rowsum g y
    let E:=rowsum (fun z=>(u z)^2) y
    let Z:=h*rowsum u y
    have gsum:V=h^2*(E-((k+l:ℕ):ℝ)) := by dsimp only [V,g,rowsum,E];rw [←Finset.mul_sum,Finset.sum_sub_distrib];simp
    have idv:1+V=h^2*E:=by rw [gsum];nlinarith only [hn]
    have ep:0≤E:=Finset.sum_nonneg fun i _=>sq_nonneg _
    have vp: -1≤V:=by linarith [mul_nonneg (sq_nonneg h) ep]
    have empty:sqrt (1+V)=0 → Z=0 := by
      intro e0;rw [idv,sqrt_mul (sq_nonneg h),sqrt_sq h0.le] at e0
      have E0:E=0:=(Real.sqrt_eq_zero ep).mp ((mul_eq_zero.mp e0).resolve_left h0.ne')
      have hz (i:Fin (k+l)): (u (y i))^2=0:= (Finset.sum_eq_zero_iff_of_nonneg (fun (j:Fin (k+l)) _=>sq_nonneg (u (y j)))).mp E0 i (Finset.mem_univ i)
      have uz (i:Fin (k+l)):u (y i)=0:=by nlinarith [hz i]
      simp [Z,rowsum,uz]
    have exactR:curve u CapFourier.root0 y=Z/sqrt (1+V) := by change Z/(1+V/2+CapFourier.root0 V)=_;congr 1;unfold CapFourier.root0;ring
    have truth:¬ (exceed weak t (curve u CapFourier.root0 y) ↔ exceed weak t (curve u (fun v=>χ v*CapFourier.root0 v) y)) := by
      rcases hy with ⟨lh,rh⟩|⟨rh,lh⟩
      · exact fun w=>rh (w.mp lh)
      · exact fun w=>lh (w.mpr rh)
    rw [exactR] at truth
    have eqv: V=rowsum g (S y).1+rowsum g (S y).2:=splitF g
    have point:=LaplaceStrip.cap_crossing (z:=Z) (x:=t) (v:=rowsum g (S y).1) (w:=rowsum g (S y).2) (b:=b) (θ:=χ V) tn
      (eqv ▸ vp) bn (c0 _) (c1 _) (eqv ▸ keep V) (eqv ▸ empty) weak
    have Vc:curve u (fun v=>χ v*CapFourier.root0 v) y=Z/(1+V/2+χ V*CapFourier.root0 V):=rfl
    rw [Vc] at truth
    have tests:=point (by dsimp only;rw [←eqv];exact truth)
    have frow:rowsum f y=Z-t*V/2:=by
      dsimp only [f,rowsum,Z,V,g];rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum];ring
    rw [←eqv,←frow,splitF f] at tests
    rcases tests with L|R
    · exact Or.inl L
    · exact Or.inr ⟨R.1,by simpa [add_comm] using R.2⟩
  have pa:=splitRows_measure μ k l
  have pb:MeasurePreserving (Prod.swap ∘ S) Q ((array μ l).prod (array μ k)) := Measure.measurePreserving_swap.comp pa
  exact (measureReal_mono (μ:=Q) sub).trans ((measureReal_union_le ..).trans_eq (congrArg₂ (·+·)
    (pa.measureReal_preimage (marked_meas fm gm t (b/2)).nullMeasurableSet) (pb.measureReal_preimage (marked_meas fm gm t (b/2)).nullMeasurableSet)))
end SelfNormalized.PhysicalTail
end
