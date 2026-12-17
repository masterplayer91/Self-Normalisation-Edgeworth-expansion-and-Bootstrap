import CropSigned

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped BigOperators Topology Matrix
noncomputable section
namespace SelfNormalized.GrowingGaussian
open Specification

/-- Continuous, monotone interpolation of a nonempty bounded rectangle with its ambient cube. -/
def movingBox {p:ℕ} (I:Fin p→Set ℝ) (z:Vec p) (h t:ℝ) : Set (Vec p) :=
  cube h ∩ {x | ∀i, x i∈I i ∨ |x i-z i|≤t}

theorem cube_rect {p:ℕ} (h:ℝ) : isRectangle (cube (p:=p) h) := by
  refine ⟨fun _=>Icc (-h) h, fun _=>inferInstance,?_⟩
  ext x;change (∀i,|x i|≤h)↔∀i,-h≤x i∧x i≤h;simp only [abs_le]

private theorem joined_interval {I:Set ℝ} (oi:OrdConnected I) {z:ℝ} (zi:z∈I) (t:ℝ) :
    OrdConnected {u | u∈I ∨ |u-z|≤t} := by
  by_cases tp:0≤t
  · let J:=Icc (z-t) (z+t)
    have jz:z∈J:=⟨by linarith,by linarith⟩
    have jo:OrdConnected J:=inferInstance
    have eq:{u | u∈I ∨ |u-z|≤t}=I∪J :=by
      ext u;change (u∈I ∨ |u-z|≤t) ↔ u∈I ∨ z-t≤u∧u≤z+t
      rw [abs_le];apply or_congr_right;constructor <;> rintro ⟨b,c⟩ <;> exact ⟨by linarith,by linarith⟩
    rw [eq];apply ordConnected_of_uIcc_subset_left (x:=z)
    intro u hu;rcases hu with hu|hu
    · exact (oi.uIcc_subset zi hu).trans subset_union_left
    · exact (jo.uIcc_subset jz hu).trans subset_union_right
  · have eq:{u | u∈I ∨ |u-z|≤t}=I:=by ext u;simp [show ¬|u-z|≤t by linarith [abs_nonneg (u-z)]]
    rwa [eq]

theorem moving_rect {p:ℕ} (I:Fin p→Set ℝ) (oi:∀i,OrdConnected (I i)) (z:Vec p) (zi:∀i,z i∈I i) (h t:ℝ) :
    isRectangle (movingBox I z h t) :=
  rect_inter (cube_rect h) ⟨fun i=>{u | u∈I i ∨ |u-z i|≤t},fun i=>joined_interval (oi i) (zi i) t,rfl⟩

theorem ae_coordinate_ne {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (diag:∀i,(A*A.transpose) i i=1) (i:Fin p) (a:ℝ) :
    ∀ᵐ x ∂ProjectedSandwich.factorLaw A,x i≠a := by
  apply ae_of_ae_map (μ:=ProjectedSandwich.factorLaw A) (f:=fun x:Vec p=>x i) (p:=fun y:ℝ=> y≠a) (measurable_pi_apply i).aemeasurable
  rw [ProjectedSandwich.factorLaw_marginal A diag i]
  apply (gaussianReal_absolutelyContinuous 0 (by norm_num : (1:NNReal)≠0)).ae_le
  simpa using (countable_singleton a).ae_not_mem (volume:Measure ℝ)

theorem moving_continuous {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (diag:∀i,(A*A.transpose) i i=1)
    (I:Fin p→Set ℝ) (oi:∀i,OrdConnected (I i)) (z:Vec p) (zi:∀i,z i∈I i) (h:ℝ) :
    Continuous (fun t=>gaussianBoundary A (movingBox I z h t) 0) := by
  classical
  let μ:=ProjectedSandwich.factorLaw A
  let B:=movingBox I z h
  have meas (t:ℝ):MeasurableSet (B t):=rect_measurable (moving_rect I oi z zi h t)
  let f (t:ℝ):Vec p→ℝ:=(B t).indicator 1
  have rep (t:ℝ):gaussianBoundary A (B t) 0=∫x,f t x ∂μ :=by
    rw [←ProjectedSandwich.factorLaw_boundary A (B t) (meas t)]
    exact (integral_indicator_one (μ:=μ) (meas t)).symm
  change Continuous (fun t=>gaussianBoundary A (B t) 0)
  simp_rw [rep]
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>1)
    (.of_forall (fun u=> (measurable_one.indicator (meas u)).aestronglyMeasurable))
    (.of_forall (fun u=>ae_of_all μ fun x=>by by_cases hx:x∈B u <;> simp [f,hx]))
    (integrable_const _)
  have good (i:Fin p):∀ᵐ x ∂μ, |x i-z i|≠t :=by
    filter_upwards [ae_coordinate_ne A diag i (z i+t),ae_coordinate_ne A diag i (z i-t)] with x h₁ h₂
    rcases le_or_gt (z i) (x i) with v|v
    · rw [abs_of_nonneg (sub_nonneg.mpr v)];intro e;apply h₁;linarith
    · rw [abs_of_neg (sub_neg.mpr v)];intro e;apply h₂;linarith
  filter_upwards [eventually_all.mpr good] with x hx
  have near (i:Fin p): ∀ᶠ u in 𝓝 t,(|x i-z i|≤u ↔ |x i-z i|≤t) :=by
    rcases lt_or_gt_of_ne (hx i) with v|v
    · filter_upwards [lt_mem_nhds v] with u hu;exact iff_of_true hu.le v.le
    · filter_upwards [gt_mem_nhds v] with u hu;exact iff_of_false (not_le.mpr hu) (not_le.mpr v)
  apply tendsto_const_nhds.congr' (f₂:=fun u=>f u x)
  filter_upwards [eventually_all.mpr near] with u hu
  have eq:x∈B u ↔ x∈B t := by
    change (_ ∧ ∀i,x i∈I i ∨ |x i-z i|≤u)↔ (_∧∀i,x i∈I i ∨ |x i-z i|≤t)
    simp only [hu]
  by_cases hx:x∈B t
  · simp [f,hx,eq.mpr hx]
  · simp [f,hx,mt eq.mp hx]

private theorem nonempty_enlargement {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (diag:∀i,(A*A.transpose) i i=1)
    {h η:ℝ} (hh:0≤h) {B:Set (Vec p)} (rb:isRectangle B) (sub:B⊆cube h) (nen:B.Nonempty)
    (low:gaussianBoundary A B 0≤η) (high:η≤gaussianBoundary A (cube h) 0) :
    ∃E:Set (Vec p),isRectangle E∧B⊆E∧E⊆cube h∧gaussianBoundary A E 0=η :=by
  obtain ⟨I,oi,rfl⟩:=rb
  rcases nen with ⟨z,zi⟩
  have zh:=sub zi
  let V:=movingBox I z h
  have cover (u:ℝ): {x:Vec p|∀i,x i∈I i} ⊆ V u :=fun x hx=>⟨sub hx,fun i=>Or.inl (hx i)⟩
  have V0: V 0={x:Vec p|∀i,x i∈I i}:=by
    apply Subset.antisymm _ (cover 0)
    intro x hx i
    rcases hx.2 i with mem|zero
    · exact mem
    · have eq:x i=z i:=sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm zero (abs_nonneg _)))
      simpa [eq] using zi i
  have Vh:V (2*h)=cube h:=by
    apply Subset.antisymm inter_subset_left
    intro x hx;refine ⟨hx,fun i=>Or.inr ?_⟩
    calc |x i-z i| ≤ |x i|+|z i| := abs_sub _ _
         _ ≤ 2*h := by linarith [hx i,zh i]
  have iv:=intermediate_value_Icc (show 0≤2*h by positivity) (moving_continuous A diag I oi z zi h).continuousOn
  have eqs:η∈Icc (gaussianBoundary A (V 0) 0) (gaussianBoundary A (V (2*h)) 0):=by rw [V0,Vh,mem_Icc];exact ⟨low,high⟩
  obtain ⟨u,_,e⟩:=iv eqs
  exact ⟨V u,moving_rect I oi z zi h u,cover u,inter_subset_left,e⟩

/-- Exact enlargement, including the empty initial rectangle. -/
theorem gaussian_enlargement {p:ℕ} (hp:0<p) (A:Matrix (Fin p) (Fin p) ℝ) (diag:∀i,(A*A.transpose) i i=1)
    {h η:ℝ} (hh:0≤h) {B:Set (Vec p)} (rb:isRectangle B) (sub:B⊆cube h)
    (low:gaussianBoundary A B 0≤η) (high:η≤gaussianBoundary A (cube h) 0) :
    ∃E:Set (Vec p),isRectangle E∧B⊆E∧E⊆cube h∧gaussianBoundary A E 0=η :=by
  rcases B.eq_empty_or_nonempty with emp|ne
  · subst B
    let Z:Set (Vec p):={x|∀i,x i=0}
    have rz:isRectangle Z:=⟨fun _=>{0},fun _=>inferInstance,rfl⟩
    have sz:Z⊆cube h:=fun x hx i=>by simpa [hx i] using hh
    let i:Fin p:=⟨0,hp⟩
    have nullZ:ProjectedSandwich.factorLaw A Z=0:=by
      apply measure_mono_null (s:=Z) (t:={x:Vec p|x i=0}) (fun x hx=>hx i)
      simpa only [ae_iff,not_not] using ae_coordinate_ne A diag i 0
    have g0:gaussianBoundary A Z 0=0:=by rw [←ProjectedSandwich.factorLaw_boundary A Z (rect_measurable rz)];simp [Measure.real,nullZ]
    obtain ⟨E,r,_,s,e⟩:=nonempty_enlargement A diag hh rz sz ⟨0,fun _=>rfl⟩ (g0.le.trans (ENNReal.toReal_nonneg.trans low)) high
    exact ⟨E,r,empty_subset _,s,e⟩
  · exact nonempty_enlargement A diag hh rb sub ne low high

end SelfNormalized.GrowingGaussian
