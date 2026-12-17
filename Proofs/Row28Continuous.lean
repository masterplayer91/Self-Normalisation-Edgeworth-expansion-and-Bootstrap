import Row28Line
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter RowCoefficient
open scoped BigOperators Topology Matrix ContDiff ENNReal
variable {p s r n : ℕ} {κ K M δ q : ℝ}

def slotD (D : List (Fin r × Fin p)) : List (E r p) := D.map (fun a => e a.1 a.2)

def obs28 (F : E r p → ℝ) (l : List (Fin r)) (n : ℕ) (x : Rows r p)
    (D : List (Fin r × Fin p)) (S : Finset (Fin r)) (w : Choices r) :=
  coeff28 l w *
    dirs F (vs28 l (clip n x) (delta28 n x) w ++ slotD D)
      (zclip n x S + stepSize n • pos28 l (clip n x) w)

theorem bool_ev28 (w : Choices r) :
    ∀ᶠ u : Choices r in 𝓝 w, ∀ i, (u i).1 = (w i).1 := by
  apply eventually_all.mpr
  intro i
  have c : Continuous (fun v : Choices r => (v i).1) := by fun_prop
  exact c.continuousAt.preimage_mem_nhds (isOpen_discrete {(w i).1} |>.mem_nhds rfl)

theorem pos_cont28 (l : List (Fin r)) (x : Rows r p) : Continuous (pos28 l x) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  apply continuousAt_pi.mpr
  intro i
  let b := fun u : Choices r => if i ∈ l then
    (if (w i).1 then (u i).2.val else (0:ℝ)) • ((1:ℝ),x i) else 0
  have cb : Continuous b := by
    unfold b
    split_ifs <;> fun_prop
  apply cb.continuousAt.congr_of_eventuallyEq
  filter_upwards [bool_ev28 w] with u hu
  simp only [pos28,b,lam,hu i]

theorem coeff_cont28 (l : List (Fin r)) : Continuous (coeff28 l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    have c : Continuous (fun w : Choices r => fac28 (w i)) := by
      apply continuous_iff_continuousAt.mpr
      intro w
      let b := fun u : Choices r => if (w i).1 then 2*(1-(u i).2.val) else 2
      have cb : Continuous b := by unfold b; split_ifs <;> fun_prop
      apply cb.continuousAt.congr_of_eventuallyEq
      filter_upwards [bool_ev28 w] with u hu
      simp only [fac28,b,hu i]
    exact c.mul ih

theorem obs_cont28 {F : E r p → ℝ} (sm : ContDiffOn ℝ ∞ F U)
    (l : List (Fin r)) (n : ℕ) (x : Rows r p) (D : List (Fin r × Fin p))
    (S : Finset (Fin r)) (mem : ∀ w, zclip n x S + stepSize n • pos28 l (clip n x) w ∈ U) :
    Continuous (obs28 F l n x D S) := by
  unfold obs28
  apply (coeff_cont28 l).mul
  apply continuous_iff_continuousAt.mpr
  intro w
  let V := vs28 l (clip n x) (delta28 n x) w ++ slotD D
  let Z := fun u => zclip n x S + stepSize n • pos28 l (clip n x) u
  have cz : Continuous Z := continuous_const.add (continuous_const.smul (pos_cont28 _ _))
  have c : Continuous (fun u => dirs F V (Z u)) :=
    (dirs_smooth F sm V).continuousOn.comp_continuous cz mem
  apply c.continuousAt.congr_of_eventuallyEq
  filter_upwards [bool_ev28 w] with u hu
  simp only [Z,V,vs28,hu]

theorem pos_upd28 {i : Fin r} {l : List (Fin r)} (ni : i ∉ l)
    (x : Rows r p) (w : Choices r) (b : Bool) (a : Seg) :
    pos28 (i::l) x (upd i b (w,a)) =
      pos28 l x w + (if b then a.val else (0:ℝ)) • v28 x i := by
  funext k
  by_cases h : k = i
  · subst k
    cases b <;> simp [pos28,ni,upd,v28,lam]
  cases b <;> simp [pos28,h,upd,v28,lam,Pi.single_eq_of_ne h]

theorem vs_upd28 {i : Fin r} {l : List (Fin r)} (ni : i ∉ l)
    (x d : Rows r p) (w : Choices r) (b : Bool) (a : Seg) :
    vs28 (i::l) x d (upd i b (w,a)) =
      (if b then [v28 x i,v28 x i] else [d28 d i]) ++ vs28 l x d w := by
  unfold vs28
  rw [List.flatMap_cons]
  congr 1
  · simp [upd]
  apply List.flatMap_congr
  intro j hj
  have ne : j ≠ i := fun e => ni (e ▸ hj)
  simp [upd,ne]

theorem coeff_upd28 {i : Fin r} {l : List (Fin r)} (ni : i ∉ l)
    (w : Choices r) (b : Bool) (a : Seg) :
    coeff28 (i::l) (upd i b (w,a)) = fac28 (b,a) * coeff28 l w := by
  unfold coeff28
  rw [List.map_cons,List.prod_cons]
  congr 1
  · simp [upd]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  have ne : j ≠ i := fun e => ni (e ▸ hj)
  simp [upd,ne]

theorem off28 {i : Fin r} {l : List (Fin r)} (ni : i ∉ l)
    (x d : Rows r p) (w : Choices r) (D : List (Fin r × Fin p)) :
    ∀ v ∈ vs28 l x d w ++ slotD D, (v i).1 = 0 := by
  intro v hv
  rcases List.mem_append.mp hv with hv|hv
  · obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hv
    have ne : i ≠ j := fun e => ni (e.symm ▸ hj)
    split_ifs at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h <;>
      subst v <;> simp [v28,d28,ne]
  obtain ⟨⟨k,j⟩,_,rfl⟩ := List.mem_map.mp hv
  by_cases e' : i=k <;> simp [e,e',Pi.single_apply]

theorem dirs_chain28 (F : E r p → ℝ) (vs ws : List (E r p)) :
    dirs F (vs ++ ws) = dirs (dirs F ws) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.cons_append,dirs,ih]; rfl

theorem insert_dir28 {F : E r p → ℝ} (sm : ContDiffOn ℝ ∞ F U) (v : E r p)
    (vs ws : List (E r p)) (z : E r p) (hz : z ∈ U) :
    dirs F (vs ++ v::ws) z = dir v (dirs F (vs ++ ws)) z := by
  have a := dirs_commute (dirs_smooth F sm ws) v vs z hz
  rw [dirs] at a
  rw [dirs_chain28 _ vs ws,a,← dirs_chain28,List.append_assoc]
  rfl
end SelfNormalized.FixedEndpoint.Short
