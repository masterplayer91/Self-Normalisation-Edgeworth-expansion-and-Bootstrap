import TransverseFittedStrip
open MeasureTheory Set Real Function
open scoped BigOperators ContDiff Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open BootstrapInterpolation Specification Experiments OrdinaryCLT
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]

private theorem frozen_observation_width {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)(ν:Measure Y)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (F:X×Y→ℝ)(mf:Measurable F)(w:X→ℝ)(mw:Measurable w)(iw:Integrable w μ)(pw:∀x,0≤w x)
    (L e:ℝ)(fit:∀x t,0≤t→ν.real {y| |F (x,y)|≤t}≤L*t+e):
    (μ.prod ν).real {z| |F z|≤2*w z.1}≤2*L*(∫x,w x ∂μ)+e:=by
  let S:={z:X×Y| |F z|≤2*w z.1}
  have ms:MeasurableSet S:=measurableSet_le mf.abs (measurable_const.mul (mw.comp measurable_fst))
  have si:Integrable (fun x=>ν.real ((Prod.mk x) ⁻¹' S)) μ:=by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (measurable_measure_prodMk_left ms).ennreal_toReal.aestronglyMeasurable
    exact ae_of_all _ (fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] using (measureReal_le_one (μ:=ν) (s:=(Prod.mk x) ⁻¹' S)))
  have eq:(μ.prod ν).real S=∫x,ν.real ((Prod.mk x) ⁻¹' S) ∂μ:=by
    simp only [measureReal_def,Measure.prod_apply ms]
    exact (integral_toReal (measurable_measure_prodMk_left ms).aemeasurable (ae_of_all _ (fun _=>measure_lt_top ν _))).symm
  change (μ.prod ν).real S≤_;rw [eq]
  have bd(x:X):ν.real ((Prod.mk x) ⁻¹' S)≤(2*L)*w x+e:=
    (fit x (2*w x) (by linarith only [pw x])).trans_eq (by ring)
  apply (integral_mono si ((iw.const_mul _).add (integrable_const _)) bd).trans_eq
  change (∫x,(2*L)*w x+e ∂μ)=_
  rw [integral_add (iw.const_mul _) (integrable_const _),integral_const_mul,integral_const];simp

private theorem glue_vector_sum {X V:Type*}[MeasurableSpace X][AddCommMonoid V]{m k:ℕ}(z:(Fin m→X)×(Fin k→X))(f:X→V):
    (∑i,f (glue m k z i))=(∑i,f (z.1 i))+(∑i,f (z.2 i)):=by
  let e:Fin m ⊕ Fin k ≃ Fin (m+k):=finSumFinEquiv
  rw [←Equiv.sum_comp e (fun i=>f (glue m k z i)),Fintype.sum_sum_type]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    simp only [glue,MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply,e,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm,Equiv.sumPiEquivProdPi_symm_apply]

/-- The same fixed-width regularizations of two closed half-block face
indicators used in signed row replacement control the *same-sample* random
sixth-price strip. No sixth-order polynomial Fourier coordinates are required. -/
theorem physical_price_shell {p m k:ℕ}[NeZero m][NeZero k](P:RowLaw p)(Y:Vec p→E)(my:Measurable Y)
    {M H ε W:ℝ}(mom:momentBound P 6 M)(hp:0≤H)(ep:0<ε)(wp:0≤W)(r:ℕ)(one:1≤r)
    (F:E→ℝ)(mf:Measurable F)(v:E)(vn:‖v‖≤1)(mono:∀x:E,∀s:ℝ,0≤s→F x+s/2≤F (x+s • v)):
    let Q:=(P:Measure (Vec p)).map Y
    letI:IsProbabilityMeasure Q:=isProbabilityMeasure_map my.aemeasurable
    let S:={z:E|F z≤0}
    let I:=indicatorTest S (measurableSet_le mf measurable_const)
    (∀j∈({m,k}:Finset ℕ),RegularApprox r ε H ((step Q)^[j] I)) →
    ∀b:E,(Measure.pi (fun _:Fin (m+k)=>(P:Measure (Vec p)))).real {z|
      |F (b+∑i,Y (z i))|≤W*sixthPrice z}≤
      (16*H*W*(1+(p:ℝ)*M))/((m+k:ℕ):ℝ)^2+(4+4*H)*ε:=by
  intro Q S I regs b
  letI:IsProbabilityMeasure Q:=isProbabilityMeasure_map my.aemeasurable
  let n:ℝ:=(m+k:ℕ)
  let μ:=Measure.pi (fun _:Fin m=>(P:Measure (Vec p)));let ν:=Measure.pi (fun _:Fin k=>(P:Measure (Vec p)))
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _;letI:IsProbabilityMeasure ν:=Measure.pi.instIsProbabilityMeasure _
  let w:=fun {j:ℕ}(x:Rows j p)=>W*(1+samplePower x 6)/n^2
  have wm {j:ℕ}:Measurable (w (j:=j)):=by dsimp [w,samplePower];fun_prop
  have wn{j:ℕ}(x:Rows j p):0≤w x:=by dsimp [w,samplePower];positivity
  have bounds(j:ℕ)[NeZero j]:let D:=Measure.pi (fun _:Fin j=>(P:Measure (Vec p)))
      Integrable (w (j:=j)) D ∧ (∫x,w x ∂D)≤W*(1+(p:ℝ)*M)/n^2:=by
    intro D;haveI:IsProbabilityMeasure D:=Measure.pi.instIsProbabilityMeasure _
    obtain ⟨ii,bd⟩:=integrated_samplePower (n:=j) P mom
    refine ⟨(((integrable_const (μ:=D) (1:ℝ)).add ii).const_mul W).div_const _,?_⟩
    dsimp only [w];rw [integral_div,integral_const_mul,integral_add (integrable_const _) ii,integral_const,measureReal_univ_eq_one,one_smul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left bd _) wp) (sq_nonneg _)
  let L:=4*H;let e:=(2+2*H)*ε
  have sectionBd(j:ℕ)(cj:j∈({m,k}:Finset ℕ))(t:E)(u:ℝ)(up:0≤u):
      (Measure.pi (fun _:Fin j=>(P:Measure (Vec p)))).real {y| |F (t+∑i,Y (y i))|≤u}≤L*u+e:=by
    have mp:=measurePreserving_pi (fun _:Fin j=>(P:Measure (Vec p))) (fun _:Fin j=>Q) (f:=fun _=>Y) (fun _=>show MeasurePreserving Y _ _ from ⟨my,rfl⟩)
    have me:MeasurableSet {y:Fin j→E| |F (t+∑i,y i)|≤u}:=measurableSet_le (mf.comp (by fun_prop)).abs measurable_const
    have pa:=mp.measureReal_preimage me.nullMeasurableSet
    exact pa.trans_le (translated_half_block_strip Q j r one F mf v vn mono ep hp (regs j cj) t u up)
  let FF:=fun z:Rows m p×Rows k p=>F ((b+∑i,Y (z.1 i))+∑i,Y (z.2 i))
  have fm:Measurable FF:=mf.comp (by fun_prop)
  have low:=frozen_observation_width μ ν FF fm w wm (bounds m).1 wn L e (fun x t ht=>sectionBd k (by simp) (b+∑i,Y (x i)) t ht)
  have high:=frozen_observation_width ν μ (FF∘Prod.swap) (fm.comp measurable_swap) w wm (bounds k).1 wn L e (by
    intro y t ht
    have bd:=sectionBd m (by simp) (b+∑i,Y (y i)) t ht
    simpa only [FF,comp_apply,Prod.swap_prod_mk,add_right_comm b] using bd)
  let A:={z:Rows m p×Rows k p| |FF z|≤2*w z.1}
  let B:={z:Rows k p×Rows m p| |FF z.swap|≤2*w z.1}
  have mb:MeasurableSet B:=measurableSet_le (fm.comp measurable_swap).abs (measurable_const.mul (wm.comp measurable_fst))
  have sw:(μ.prod ν).real (Prod.swap ⁻¹' B)=(ν.prod μ).real B:=by simp only [measureReal_def];rw [←Measure.map_apply measurable_swap mb,Measure.prod_swap]
  let T:=glue (X:=Vec p) m k
  have pre:T ⁻¹' {z| |F (b+∑i,Y (z i))|≤W*sixthPrice z}⊆A∪Prod.swap ⁻¹' B:=by
    rintro ⟨x,y⟩ h
    change |F (b+∑i,Y (glue m k (x,y) i))|≤W*sixthPrice (glue m k (x,y)) at h
    rw [glue_vector_sum,←add_assoc] at h
    have cost:W*sixthPrice (glue m k (x,y))≤w x+w y:=by
      change W*((1+samplePower (glue m k (x,y)) 6)/n^2)≤W*(1+samplePower x 6)/n^2+W*(1+samplePower y 6)/n^2
      rw [←mul_div_assoc,←add_div];apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc W*(1+samplePower (glue m k (x,y)) 6)≤W*(1+(samplePower x 6+samplePower y 6)):=mul_le_mul_of_nonneg_left (add_le_add_left (average_glue_le x y) _) wp
           _≤_:=by nlinarith only [wp]
    have hv:|FF (x,y)|≤w x+w y:=h.trans cost
    rcases le_total (w x) (w y) with l|l
    · right;change |FF (x,y)|≤2*w y;linarith only [hv,l]
    · left;change |FF (x,y)|≤2*w x;linarith only [hv,l]
  have c: (μ.prod ν).real (T ⁻¹' {z| |F (b+∑i,Y (z i))|≤W*sixthPrice z})≤(μ.prod ν).real A+(ν.prod μ).real B:=
    (measureReal_mono pre).trans ((measureReal_union_le ..).trans_eq (congrArg ((μ.prod ν).real A+·) sw))
  rw [←(glue_preserves (P:Measure (Vec p)) m k).map_eq];simp only [Measure.real,MeasurableEquiv.map_apply]
  change (μ.prod ν).real (T ⁻¹' _)≤_
  change (μ.prod ν).real A≤_ at low;change (ν.prod μ).real B≤_ at high
  have pos:0≤2*L:=by dsimp [L];positivity
  apply c.trans ((add_le_add low high).trans _)
  have b₁:=mul_le_mul_of_nonneg_left (bounds m).2 pos;have b₂:=mul_le_mul_of_nonneg_left (bounds k).2 pos
  apply (add_le_add (add_le_add_right b₁ e) (add_le_add_right b₂ e)).trans_eq
  dsimp only [e,L,n];ring
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.physical_price_shell
