import WordEuler

open MeasureTheory ProbabilityTheory Set Real Filter Metric
open scoped BigOperators Topology Matrix
noncomputable section
namespace SelfNormalized.GrowingGaussian
open Specification OperatorCylinder

private theorem word_add {p} {U:Set (Params p)} (ho:IsOpen U) {F G:Params p→ℝ}
    (hf:ContDiffOn ℝ SmoothOrder F U) (hg:ContDiffOn ℝ SmoothOrder G U) (w:List (Slot p)) :
    EqOn (evalWord (fun v=>F v+G v) w) (fun v=>evalWord F w v+evalWord G w v) U := by
  induction w with
  | nil=>exact fun _ _=>rfl
  | cons j w ih=>
    intro v hv;change partialSlot j (evalWord _ w) v=_
    rw [slot_germ ho ih j hv]
    have d:=(along_d ho (evalWord_smooth ho hf w) j hv).add (along_d ho (evalWord_smooth ho hg w) j hv)
    simpa only [evalWord,partialSlot,update_move] using d.deriv

private theorem word_const {p} {U:Set (Params p)} (ho:IsOpen U) {F:Params p→ℝ}
    (hf:ContDiffOn ℝ SmoothOrder F U) (c:ℝ) (w:List (Slot p)) :
    EqOn (evalWord (fun v=>c*F v) w) (fun v=>c*evalWord F w v) U := by
  induction w with
  | nil=>exact fun _ _=>rfl
  | cons j w ih=>
    intro v hv;change partialSlot j (evalWord _ w) v=_
    rw [slot_germ ho ih j hv]
    have d:=(along_d ho (evalWord_smooth ho hf w) j hv).const_mul c
    simpa only [evalWord,partialSlot,update_move] using d.deriv

private theorem word_sum {p N} {U:Set (Params p)} (ho:IsOpen U) (F:Fin N→Params p→ℝ)
    (hf:∀i,ContDiffOn ℝ SmoothOrder (F i) U) (w:List (Slot p)) :
    EqOn (evalWord (fun v=>∑i,F i v) w) (fun v=>∑i,evalWord (F i) w v) U := by
  induction w with
  | nil=>exact fun _ _=>rfl
  | cons j w ih=>
    intro v hv;change partialSlot j (evalWord _ w) v=_
    rw [slot_germ ho ih j hv]
    have d:=HasDerivAt.sum (u:=Finset.univ) (fun i _=>along_d ho (evalWord_smooth ho (hf i) w) j hv)
    simpa only [evalWord,partialSlot,update_move] using d.deriv

theorem word_pde_at_zero {p} {U:Set (Params p)} (ho:IsOpen U) (hz:(0:Params p)∈U) {F:Params p→ℝ}
    (hf:ContDiffOn ℝ SmoothOrder F U) (R:Matrix (Fin p) (Fin p) ℝ) (j:Fin p)
    (pde:∀v∈U,2*(1+v (.inr j))*evalWord F [.inr j] v =
        -v (.inl j)*evalWord F [.inl j] v - ∑i,R j i*evalWord F [.inl i,.inl j] v)
    (w:List (Slot p)) :
    2* evalWord F (w++[.inr j]) 0 =
      -(2*(wordMultiplicity (.inr j) w:ℝ)+(wordMultiplicity (.inl j) w:ℝ))*evalWord F w 0 -
      ∑i,R j i*evalWord F (w++[.inl i,.inl j]) 0 := by
  let G (s:Slot p) := partialSlot s F
  let E (s:Slot p) (v:Params p):=v s*G s v
  let T (i:Fin p):=evalWord F [.inl i,.inl j]
  let Z (v:Params p):=∑i,R j i*T i v
  have g (s:Slot p):ContDiffOn ℝ SmoothOrder (G s) U:=partial_smooth ho hf s
  have he (s:Slot p):ContDiffOn ℝ SmoothOrder (E s) U :=
    (contDiff_apply ℝ ℝ s).contDiffOn.mul (g s)
  have ht (i:Fin p):ContDiffOn ℝ SmoothOrder (T i) U:=evalWord_smooth ho hf _
  have hc (i:Fin p):ContDiffOn ℝ SmoothOrder (fun v=>R j i*T i v) U:=contDiffOn_const.mul (ht i)
  have hZ:ContDiffOn ℝ SmoothOrder Z U:=ContDiffOn.sum (fun i _=>hc i)
  have ident:EqOn (fun v=>2*(G (.inr j) v+E (.inr j) v)) (fun v=>(-1:ℝ)*(E (.inl j) v+Z v)) U := by
    intro v hv
    have t:=pde v hv
    change 2*(1+v (.inr j))*G (.inr j) v= -v (.inl j)*G (.inl j) v-Z v at t
    dsimp only [E];linear_combination t
  have d:=derivative_germ ho ident w hz
  rw [word_const ho ((g _).add (he _)) 2 w hz,word_const ho ((he _).add hZ) (-1) w hz] at d
  dsimp only at d
  rw [word_add ho (g (.inr j)) (he (.inr j)) w hz,word_add ho (he (.inl j)) hZ w hz] at d
  dsimp only at d
  have eg (s:Slot p) : evalWord (E s) w 0=(wordMultiplicity s w:ℝ)*evalWord F w 0 := by
    simpa only [E,G,Pi.zero_apply,zero_mul,zero_add] using word_euler ho hf s w hz
  have gs:evalWord (G (.inr j)) w 0=evalWord F (w++[.inr j]) 0:=congrFun (word_append F w [.inr j]) 0
  rw [eg,eg,gs,word_sum ho _ hc w hz] at d
  simp_rw [word_const ho (ht _) _ w hz] at d
  have zz (i:Fin p):evalWord (T i) w 0=evalWord F (w++[.inl i,.inl j]) 0 :=
    congrFun (word_append F w [.inl i,.inl j]) 0
  simp_rw [zz] at d
  linarith

private theorem sp_point_smooth {p} {U:Set (Params p)} {P:Params p→Vec p→ℝ} (hp:SP U P) (y:Vec p) :
    ContDiffOn ℝ SmoothOrder (fun v=>P v y) U := by
  induction hp with
  | coeff _ h=>exact h
  | coord i=>exact contDiffOn_const
  | add _ _ ih jh=>exact ih.add jh
  | mul _ _ ih jh=>exact ih.mul jh

theorem smooth_density_kernel {p} (H:Matrix (Fin p) (Fin p) ℝ) {l:ℝ} (hl:0<l)
    (lo:∀x:Vec p,l*qsize x≤GaussianOrthant.bil H x x) (y:Vec p) :
    ContDiffOn ℝ SmoothOrder (fun z=>densityKernel H z y) (box p) := by
  obtain ⟨P,E,hP,hE,bd,den⟩:=source_kernel_chart H hl lo
  exact ((sp_point_smooth hP y).mul (sp_point_smooth hE y).exp).congr (fun v _=>(den v y).symm)

theorem boundary_multiplicity_identity {p} (A H:Matrix (Fin p) (Fin p) ℝ) (sym:∀i j,H i j=H j i)
    (inv:H*(A*A.transpose)=1) {l:ℝ} (hl:0<l) (lo:∀x:Vec p,l*qsize x≤GaussianOrthant.bil H x x)
    {B:Set (Vec p)} (hB:MeasurableSet B) (j:Fin p) (w:List (Slot p)) :
    let F:=gaussianBoundary A B
    2*evalWord F (w++[.inr j]) 0 =
      -(2*(wordMultiplicity (.inr j) w:ℝ)+(wordMultiplicity (.inl j) w:ℝ))*evalWord F w 0 -
      ∑i,(A*A.transpose) j i*evalWord F (w++[.inl i,.inl j]) 0 := by
  intro F
  have hz:(0:Params p)∈box p:=mem_ball_self (by norm_num)
  let D (w:List (Slot p)) (y:Vec p):=evalWord (fun z=>densityKernel H z y) w 0
  have ig (z:List (Slot p)):Integrable (D z) (volume.restrict B):=
    (boundary_word_integral A H inv hl lo z hz hB).1.restrict
  have eq (z:List (Slot p)):evalWord F z 0=∫y in B,D z y:=(boundary_word_integral A H inv hl lo z hz hB).2
  have pm (y:Vec p): 2*D (w++[.inr j]) y =
      -(2*(wordMultiplicity (.inr j) w:ℝ)+(wordMultiplicity (.inl j) w:ℝ))*D w y -
      ∑i,(A*A.transpose) j i*D (w++[.inl i,.inl j]) y := by
    apply word_pde_at_zero (U:=box p) isOpen_ball hz (smooth_density_kernel H hl lo y)
    intro v hv
    have n : ‖v‖<1/2 := by simpa [box,mem_ball] using hv
    have b := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/2)).mp n.le (.inr j)
    rw [Real.norm_eq_abs] at b
    exact density_scale_pde _ H sym (Matrix.mul_eq_one_comm.mp inv) v y j (by linarith [(abs_le.mp b).1])
  simp_rw [eq,←integral_const_mul]
  rw [←integral_finset_sum,←integral_sub]
  · exact integral_congr_ae (ae_of_all _ pm)
  · exact (ig w).const_mul _
  · exact integrable_finset_sum _ (fun i _=>(ig _).const_mul _)
  · exact fun i _=>(ig _).const_mul _

theorem boundary_word_perm {p} (A H:Matrix (Fin p) (Fin p) ℝ)
    (inv:H*(A*A.transpose)=1) {l:ℝ} (hl:0<l) (lo:∀x:Vec p,l*qsize x≤GaussianOrthant.bil H x x)
    {B:Set (Vec p)} (hB:MeasurableSet B) {w w':List (Slot p)} (perm:List.Perm w w') :
    evalWord (gaussianBoundary A B) w 0=evalWord (gaussianBoundary A B) w' 0 := by
  have hz:(0:Params p)∈box p:=mem_ball_self (by norm_num)
  rw [(boundary_word_integral A H inv hl lo w hz hB).2,(boundary_word_integral A H inv hl lo w' hz hB).2]
  exact integral_congr_ae (ae_of_all _ (fun y=>word_perm isOpen_ball (smooth_density_kernel H hl lo y) perm hz))

end SelfNormalized.GrowingGaussian
