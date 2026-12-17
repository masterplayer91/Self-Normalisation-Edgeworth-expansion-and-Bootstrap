import PhysicalLowDisk
import RealSourceJet
noncomputable section
open Complex MeasureTheory Filter Set
open scoped BigOperators Matrix NNReal
set_option maxHeartbeats 900000
namespace SelfNormalized.ProjectionDisk
open Specification
theorem iid_marked_poly_bound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {n k:ℕ} (c:Fin k→ℂ) {δ:ℝ≥0} (hd:0<δ)
    (S T : Ω→ℂ) (V:Fin k→Ω→ℂ) (hs:Measurable S) (ht:Measurable T) (hv:∀i,Measurable (V i))
    (K:ℝ) (hk:0≤K) (bd:∀x,‖S x‖≤K ∧ ‖T x‖≤K ∧ ∀i,‖V i x‖≤K) (G:ℂ)
    {R:ℝ≥0} (hr:0<R) (m:ℕ) {L H:ℝ} (hl:0<L) (hh:0≤H) (scale:Real.exp 1*((k:ℝ)+m)≤L*(δ:ℝ)/2)
    (jet:∀src:Fin k→ℂ,(∑i,‖src i‖)≤L →
       let F:=normalizedKernel μ n S (markSource T V src) G
       ‖∑j∈Finset.range (m+1),diskCoeff F R j‖≤H) :
    let samp:=Measure.pi (fun _:Fin n=>μ)
    let s:=rowTotal (n:=n) S
    let t:=fun x:Fin n→Ω=>rowTotal T x-G/2
    let v:=fun j (x:Fin n→Ω)=>rowTotal (V j) x
    ‖sourceMarkSum (fun src=>∑j∈Finset.range (m+1),
      markedRowCoefficient samp s (fun x=>t x+∑i,src i*v i x) j) m (curvatureMultiCoeff c δ)‖ ≤
        2*(Real.exp ((∑i,‖c i‖)*(δ:ℝ)^2/2)*H) :=by
  intro samp s t v
  let M:ℝ:=n*K+‖G/2‖
  have hb (f:Ω→ℂ) (bf:∀x,‖f x‖≤K) (x:Fin n→Ω) : ‖rowTotal f x‖≤n*K :=
    (norm_sum_le ..).trans (by simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin n) _=> bf (x i))))
  have mh (f:Ω→ℂ) (mf:Measurable f) : Measurable (rowTotal (n:=n) f) :=
    Finset.measurable_sum _ fun i _=>mf.comp (measurable_pi_apply i)
  have hGC:=markedRowJet_smooth samp s t v (mh _ hs) ((mh _ ht).sub_const _)
    (fun i=>mh _ (hv i)) M (by unfold M;positivity) (by
      intro x
      refine ⟨(hb S (fun x=>(bd x).1) x).trans (le_add_of_nonneg_right (norm_nonneg _)),?_,?_⟩
      · exact (norm_sub_le ..).trans (add_le_add_right (hb T (fun x=>(bd x).2.1) x) _)
      · intro i;exact (hb _ (fun x=>(bd x).2.2 i) x).trans (le_add_of_nonneg_right (norm_nonneg _))) m
  apply sourceMarkSum_le _ hGC m _ H _ L δ hh (Real.exp_pos _).le hl (by exact_mod_cast hd) _
    (fun j _ a=>curvatureMultiCoeff_bound c _ (by exact_mod_cast hd) j a) scale
  intro src hsrc
  have mm:Measurable (markSource T V src):=ht.add (Finset.measurable_sum _ (fun i _=>(hv i).const_mul _))
  let W:=K+∑i,‖src i‖*K
  have w0:0≤∑i,‖src i‖*K:=Finset.sum_nonneg fun i _=>mul_nonneg (norm_nonneg _) hk
  have bound (x:Ω):‖S x‖≤W ∧ ‖markSource T V src x‖≤W:=by
    refine ⟨(bd x).1.trans (le_add_of_nonneg_right w0),(norm_add_le ..).trans (add_le_add (bd x).2.1 ?_)⟩
    apply (norm_sum_le ..).trans (Finset.sum_le_sum _)
    intro i _
    rw [norm_mul];exact mul_le_mul_of_nonneg_left ((bd x).2.2 i) (norm_nonneg _)
  have nt (x:Fin n→Ω):rowTotal (markSource T V src) x-G/2=t x+∑i,src i*v i x:=by
    unfold rowTotal markSource t v
    simp only [Finset.sum_add_distrib,rowTotal,Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun j i=>src i*V i (x j))]
    ring
  have fc (d:ℕ) :=normalized_cauchy_coefficient μ n S (markSource T V src) hs mm W
    (by unfold W;linarith) bound G hr d
  simpa only [nt] using (show ‖∑j∈Finset.range (m+1),markedRowCoefficient samp s
     (fun x=>rowTotal (markSource T V src) x-G/2) j‖≤H from by
    convert jet src hsrc using 2
    apply Finset.sum_congr rfl
    intro j _; exact (fc j).symm)
end SelfNormalized.ProjectionDisk
namespace SelfNormalized.CutProjection
open Specification Experiments ProjectionDisk OperatorCylinder

theorem row_poly_envelope {q M A:ℝ} (hq:3≤q) (hm:0≤M) (a1:1≤A) (s:ℕ) (hs:2≤s) :
    ∀ᶠ D:ℝ in atTop, ∀ {k p n:ℕ} (m:ℕ) (P:RowLaw p) (J:Finset (Fin p)) (a b:Fin p→ℂ)
      (d:Fin k→Fin p→ℂ) (c:Fin k→ℂ) (sym:Bool) (δ:ℝ≥0) (L:ℝ),
      0<n → 0<p → J.Nonempty → momentBound P q M → standardRows P →
      (sym=true → q≤4 ∧ ∀ i j l,(∫ z:Vec p,z i*z j*z l ∂(P:Measure _))=0) →
      tailScale n p q≤Real.exp (1-D) → (sym=false → (wScale n p)^s≤Real.exp (1-D)) →
      (J.card:ℝ)≤A*D → sourceMass J a ≤ A*D^(3/2:ℝ)*paperX n p →
      (∀src:Fin k→ℂ,(∑i,‖src i‖)≤L → sourceMass J (scatterSource b d src)≤A*D^(5/2:ℝ)*(paperX n p)^2) →
      0<δ → 0<L → Real.exp 1*((k:ℝ)+m)≤L*(δ:ℝ)/2 →
      let τ := (D*paperX n p)⁻¹
      let μ := Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
      let N := rowTotal (n:=n) (complexLinear J a τ)
      let T := fun x:Fin n→Vec p=>rowTotal (complexSquares J b τ) x-gaussianQuadratic P J a n/2
      let V := fun i (x:Fin n→Vec p)=>rowTotal (complexSquares J (d i) τ) x
      ‖sourceMarkSum (fun src=>∑ j∈Finset.range (m+1),
          markedRowCoefficient μ N (fun x=>T x+∑i,src i*V i x) j) m (curvatureMultiCoeff c δ)‖ ≤
        2*(Real.exp ((∑i,‖c i‖)*(δ:ℝ)^2/2)*4) :=by
  filter_upwards [paper_kernel_normalizer hq hm a1 s hs,paper_population_jet hq hm a1 s hs,
    (tendsto_rpow_atTop (by norm_num :(0:ℝ)<1/8)).eventually_ge_atTop 2] with D norm jet rv2
  intro k p n m P J a b d c sym δ L hn hp hJ mom std zero tail cub card na nb hδ hL scale τ μ N T V
  let R:ℝ≥0:=(D^(1/8:ℝ)).toNNReal
  have rc:(R:ℝ)=D^(1/8:ℝ):=Real.coe_toNNReal _ (by linarith)
  have r2:2≤(R:ℝ):=rc ▸ rv2
  have r0:0<(R:ℝ):=by linarith
  obtain ⟨K,K0,bd⟩:=truncated_source_bounds J a b d τ
  apply iid_marked_poly_bound (P:Measure (Vec p)) c hδ _ _ _ (complexSource_measurable J a b τ).1
     (complexSource_measurable J a b τ).2 (fun i=>(complexSource_measurable J a (d i) τ).2)
     K K0 bd (gaussianQuadratic P J a n) (R:=R) (by exact_mod_cast r0) m hL (by norm_num) scale
  intro src hsrc
  let T:=complexSquares J (scatterSource b d src) τ
  let F:=normalizedKernel (P:Measure (Vec p)) n (complexLinear J a τ) T (gaussianQuadratic P J a n)
  let S:=∑j∈Finset.range (m+1),diskCoeff F R j
  have eq:markSource (complexSquares J b τ) (fun i=>complexSquares J (d i) τ) src = T:=by
    funext x
    unfold T markSource complexSquares scatterSource
    simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  have f2:‖F 1‖≤2:=norm P J a (scatterSource b d src) sym hn hp hJ mom std zero tail cub card na (nb _ hsrc)
  have er:=jet m P J a (scatterSource b d src) sym hn hp hJ mom std zero tail cub card na (nb _ hsrc)
  have irr:0≤(R:ℝ)⁻¹:=inv_nonneg.mpr r0.le
  have ih:(R:ℝ)⁻¹≤1/2:= by simpa only [one_div] using inv_anti₀ (by norm_num :(0:ℝ)<2) r2
  have h1:(R:ℝ)⁻¹≤1:=by linarith
  have pwr:((R:ℝ)⁻¹)^(m+1)≤(R:ℝ)⁻¹:=by simpa using pow_le_pow_of_le_one irr h1 (show 1≤m+1 by omega)
  have tail2:2*((R:ℝ)⁻¹)^(m+1)/(1-(R:ℝ)⁻¹)≤2:=(div_le_iff₀ (by linarith only [ih])).mpr (by linarith only [pwr,ih])
  have err:‖F 1-S‖≤2:=by
    apply le_trans _ tail2
    simpa only [F,S,T,τ,R,rc] using er
  rw [show (markSource _ _ src)=T from eq]
  change ‖S‖≤4
  calc _ = ‖(F 1)-(F 1-S)‖ :=by rw [sub_sub_cancel]
       _ ≤ ‖F 1‖+‖F 1-S‖ := norm_sub_le ..
       _ ≤ 4 := by linarith
end SelfNormalized.CutProjection
