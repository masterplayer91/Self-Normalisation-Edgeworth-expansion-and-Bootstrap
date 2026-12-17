import MixtureDerivatives

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.GrowingGaussian

def occupancy {p m:ℕ} (w:Fin m→Fin p) (i:Fin p) : Fin (m+1) :=
  ⟨Fintype.card {j//w j=i},by
    have h:= Fintype.card_le_of_injective (fun z:{j//w j=i}=>z.1) Subtype.val_injective
    simp only [Fintype.card_fin] at h;omega⟩

theorem occupancy_ofFn {p m:ℕ} (w:Fin m→Fin p) (i:Fin p) :
    (List.ofFn w).count i=(occupancy w i:ℕ) := by
  change _=Fintype.card {j//w j=i}
  rw [Fintype.card_subtype,Finset.card_filter]
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ]
    have h:=ih (fun j=>w j.succ)
    simp only [beq_iff_eq] at *
    rw [h];omega

theorem occupancy_sum {p m:ℕ} (w:Fin m→Fin p) : ∑i,((occupancy w i):ℕ)=m := by
  have h:=Fintype.card_congr (Equiv.sigmaFiberEquiv w)
  simpa [occupancy,Fintype.card_sigma] using h

/-- Counting the orderings of repeated slots. A word together with an
ordering of every fiber injects into the permutations of all m slots. -/
theorem ordered_fiber_card {p m:ℕ} (v:Fin p→Fin (m+1)) (hv:(∑i,((v i):ℕ))=m) :
    Fintype.card {w:Fin m→Fin p//occupancy w=v}*(∏i,((v i):ℕ).factorial) ≤ m.factorial := by
  classical
  let W:Type:={w:Fin m→Fin p//occupancy w=v}
  let D:Type:=(i:Fin p) × Fin (v i)
  let T:W→Type:=fun w=>(i:Fin p)→(Fin (v i) ≃ {k//w.val k=i})
  let enc : ((w:W) × T w) → (D≃Fin m) := fun q=>(Equiv.sigmaCongrRight q.2).trans (Equiv.sigmaFiberEquiv q.1.val)
  have label (q:(w:W) × T w) (j:D) : q.1.val (enc q j)=j.1 := (q.2 j.1 j.2).property
  have enc_inj : Function.Injective enc := by
    intro x y eq
    obtain ⟨w,f⟩:=x;obtain ⟨w',g⟩:=y
    have he : w=w' := by
      apply Subtype.ext;funext k
      obtain ⟨j,hj⟩:=(enc ⟨w,f⟩).surjective k
      rw [←hj]
      exact (label ⟨w,f⟩ j).trans (by rw [eq];exact (label ⟨w',g⟩ j).symm)
    subst w'
    apply congrArg (fun u:T w=>(⟨w,u⟩:(z:W) × T z))
    funext i;apply Equiv.ext;intro k;apply Subtype.ext
    exact congrArg (fun (e:D≃Fin m)=>e ⟨i,k⟩) eq
  have cD : Fintype.card D=m := by simpa [D,Fintype.card_sigma] using hv
  have cd := Fintype.equivOfCardEq (α:=D) (β:=Fin m) (by simpa using cD)
  have ct (w:W) : Fintype.card (T w)=∏i, ((v i):ℕ).factorial := by
    unfold T;rw [Fintype.card_pi];apply Finset.prod_congr rfl;intro i _
    have hh : (v i:ℕ)=Fintype.card {k//w.val k=i} := by
      have e:=congrFun w.property i;exact (congrArg Fin.val e).symm
    have z:=Fintype.equivOfCardEq (α:=Fin (v i)) (β:={k//w.val k=i}) (by simpa using hh)
    simp [Fintype.card_equiv z]
  have h:=Fintype.card_le_of_injective enc enc_inj
  simpa only [Fintype.card_sigma,ct,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_equiv cd,cD] using h

/-- Convert a nonnegative homogeneous Taylor bound to the ordered derivative tensor bound. -/
theorem ordered_sum_budget {p m:ℕ} (A:(Fin p→Fin (m+1))→ℝ) (ha:∀v,0≤A v)
    {r B:ℝ} (hr:0<r) (h: (∑v : Fin p→Fin (m+1) with (∑i,((v i):ℕ))=m,
      A v*(∏i,taylorWeight (v i) r))≤ B) :
    ∑w:Fin m→Fin p,A (occupancy w) ≤ (m.factorial:ℝ)*r⁻¹^m*B := by
  classical
  let V := Finset.univ.filter (fun v:Fin p→Fin (m+1)=> (∑i,((v i):ℕ))=m)
  let C := (m.factorial:ℝ)*r⁻¹^m
  have hp : 0≤C := by dsimp [C];positivity
  have wmap : ∀ w∈(Finset.univ:Finset (Fin m→Fin p)),occupancy w ∈ V := by
    intro w _;simp [V,occupancy_sum]
  rw [←Finset.sum_fiberwise_of_maps_to (g:=occupancy) wmap (fun w=>A (occupancy w))]
  change _≤C*B
  apply le_trans _ (mul_le_mul_of_nonneg_left h hp)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum;intro v hv
  have deg: (∑i,((v i):ℕ))=m := (Finset.mem_filter.mp hv).2
  let n:ℕ := Fintype.card {w:Fin m→Fin p//occupancy w=v}
  let f:ℝ := ∏i,(((v i):ℕ).factorial:ℝ)
  have hf : 0<f := by dsimp [f]; exact Finset.prod_pos (fun _ _=>by positivity)
  have card : (n:ℝ)*f ≤ m.factorial := by
    dsimp [n,f];exact_mod_cast ordered_fiber_card v deg
  have eq : (∑w ∈ Finset.univ.filter (fun w:Fin m→Fin p=>occupancy w=v),A (occupancy w))=(n:ℝ)*A v := by
    calc _ = ∑_w ∈ Finset.univ.filter (fun w:Fin m→Fin p=>occupancy w=v),A v := by
                  apply Finset.sum_congr rfl;intro w hw;rw [(Finset.mem_filter.mp hw).2]
         _ = _ := by simp [n,Fintype.card_subtype]
  rw [eq]
  have ww : (∏i,taylorWeight (v i) r)=r^m/f := by
    simp only [taylorWeight,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,deg,f]
  rw [ww]
  have aa:=mul_le_mul_of_nonneg_right ((le_div_iff₀ hf).mpr card) (ha v)
  apply aa.trans_eq
  dsimp [C];field_simp;ring

/-- Ordered tensor of actual partial derivatives of a rectangle probability
after Gaussian smoothing, for every growing derivative order and arbitrary
dependence of the inducing shift distribution. -/
theorem ordered_mixture_box_derivatives {p:ℕ} (hp:0<p) {Ω:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (I:Fin p→Set ℝ) (hi:∀i,MeasurableSet (I i))
    (Y:Fin p→Ω→ℝ) (me:∀i,Measurable (Y i)) (m:ℕ) :
    let L:=1+log p
    (∑w:Fin m→Fin p,|ddWord (mixtureBox μ I Y) (List.ofFn w) 0|) ≤
      (m.factorial:ℝ)*(safeRadius L)⁻¹^m*(sqrt (mixtureBox μ I Y 0)*exp 4) := by
  intro L
  have e : mixtureBox μ I Y=markedMixture μ I Y (fun _=>0) := by
    funext v; simp [mixtureBox,markedMixture,derivProduct,gd]
  let A (v:Fin p→Fin (m+1)):=|ddWord (mixtureBox μ I Y) (canonicalWord (fun i=>(v i:ℕ))) 0|
  have eq (w:Fin m→Fin p) : |ddWord (mixtureBox μ I Y) (List.ofFn w) 0|=A (occupancy w) := by
    dsimp only [A];simp only [e,mixture_word_derivative μ I hi Y me,canonicalWord_count,occupancy_ofFn]
  simp_rw [eq]
  apply ordered_sum_budget A (fun _=>abs_nonneg _)
  · have pp:(1:ℝ)≤p := by exact_mod_cast hp
    unfold safeRadius;apply div_pos (by norm_num);apply sqrt_pos.2
    dsimp [L];linarith [log_nonneg pp]
  · exact mixture_box_derivatives hp μ I hi Y me m

end SelfNormalized.GrowingGaussian
