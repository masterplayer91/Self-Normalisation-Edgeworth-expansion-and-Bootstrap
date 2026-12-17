import MarkProduct

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.OperatorCylinder
open ProjectionDisk Specification

local instance slotLawful {p:ℕ} : LawfulBEq (Slot p) where
  eq_of_beq := by
    rintro (a|a) (b|b) h
    · change (a==b)=true at h;rw [eq_of_beq h]
    · contradiction
    · contradiction
    · change (a==b)=true at h;rw [eq_of_beq h]
  rfl := by
    rintro (a|a) <;> change (a==a)=true <;> simp
/-- Complex derivatives of a real coordinate test agree at zero for a
holomorphic separated test.  The radius is a local condition only. -/
theorem separated_cWord {p} (f:Slot p→ℂ→ℂ)
    (h : ∀ j z, ‖z‖<1→AnalyticAt ℂ (f j) z)
    (K:ℂ) (w:List (Slot p)) (v:Params p) (hv:∀ j,|v j|<1) :
    cWord (fun u=>K*∏ i,f i (u i:ℂ)) w v =
      K*∏ i,iteratedDeriv (w.count i) (f i) (v i:ℂ) := by
  classical
  have smooth (i:Slot p) (r:ℕ) (z:ℂ) (hz:‖z‖<1) : AnalyticAt ℂ (iteratedDeriv r (f i)) z := by
    induction r with
    | zero=>simpa using h i z hz
    | succ r ih=>rw [iteratedDeriv_succ];exact ih.deriv
  induction w generalizing v with
  | nil=>simp [cWord]
  | cons j w ih=>
    rw [cWord]
    let L:=K*∏ i∈Finset.univ.erase j,iteratedDeriv (w.count i) (f i) (v i:ℂ)
    have z0:move v j 0=v := by simp [move]
    have ct:Tendsto (move v j) (𝓝 0) (𝓝 v) := by simpa only [z0] using (move_diff v j 0).continuousAt.tendsto
    have ne : ∀ᶠ u in 𝓝 v,∀ i,|u i|<1 := by
      apply Filter.eventually_all.mpr;intro i
      exact (_root_.continuous_abs.comp (continuous_apply i)).continuousAt.eventually_lt continuousAt_const (hv i)
    have germ : (fun x:ℝ=>cWord (fun u=>K*∏i,f i (u i:ℂ)) w (move v j x)) =ᶠ[𝓝 0]
       fun x=>L * iteratedDeriv (w.count j) (f j) ((v j+x:ℝ):ℂ) := by
      filter_upwards [ct.eventually ne] with x hx
      rw [ih _ hx,←Finset.prod_erase_mul _ _ (Finset.mem_univ j),←mul_assoc]
      simp only [←update_move,Function.update_self]
      congr 1
      unfold L;congr 1
      apply Finset.prod_congr rfl;intro i hi
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [germ.deriv_eq]
    let G:=iteratedDeriv (w.count j) (f j)
    have der : HasDerivAt (fun t:ℝ=>G ((v j+t:ℝ):ℂ)) (deriv G (v j:ℂ)) 0 := by
      have d := (smooth j (w.count j) (v j:ℂ) (by simpa using hv j)).differentiableAt.hasDerivAt.comp_ofReal
      have d' : HasDerivAt (fun y:ℝ=>G (y:ℂ)) (deriv G (v j:ℂ)) (v j+0) := by simpa [G] using d
      exact d'.comp_const_add _ _
    rw [(der.const_mul L).deriv,←Finset.prod_erase_mul _ _ (Finset.mem_univ j),←mul_assoc]
    congr 1
    · unfold L;congr 1
      apply Finset.prod_congr rfl;intro i hi
      simp [List.count_cons,beq_iff_eq,Ne.symm ((Finset.mem_erase.mp hi).1)]
    · simp [G,List.count_cons,beq_iff_eq,iteratedDeriv_succ]

def unitMark (c z:ℂ) := Complex.exp (-c*((1+z)^((2:ℂ)⁻¹)-1))
theorem unitMark_factor (c z:ℂ) : unitMark c z =
  Complex.exp (-c*sqrtCurvature z)*Complex.exp ((-c/2)*z) := by
  rw [←Complex.exp_add]
  unfold unitMark sqrtCurvature
  congr 1
  ring
theorem unitMark_hol (c z:ℂ) (hz:‖z‖<1) : AnalyticAt ℂ (unitMark c) z := by
  have id : unitMark c = fun t=>Complex.exp (-c*sqrtCurvature t)*Complex.exp ((-c/2)*t) := funext (unitMark_factor c)
  rw [id]
  apply DifferentiableOn.analyticAt _ (isOpen_ball.mem_nhds (by simpa using hz : z∈ball 0 1))
  intro t ht
  exact (((sqrtCurvature_analytic (by simpa using ht)).const_mul (-c)).cexp.mul
    ((differentiableAt_id.const_mul (-c/2)).cexp)).differentiableWithinAt

theorem exactMark_separate {p} (c v:Fin p→ℂ) : exactMark c v=∏i,unitMark (c i) (v i) := by
  unfold exactMark unitMark
  rw [←Complex.exp_sum,←Finset.sum_neg_distrib]
  congr 1;apply Finset.sum_congr rfl;intro i _;ring

def scatterWord {p} (w:List (Slot p)) : List (Fin p) :=
  w.filterMap (Sum.elim (fun _=>none) some)
theorem scatterWord_count {p} (w:List (Slot p)) (i:Fin p) :
     (scatterWord w).count i=w.count (.inr i) := by
  induction w with
  | nil=>rfl
  | cons x xs ih=>cases x with
    | inl j=>simpa [scatterWord,List.count_cons] using ih
    | inr j=>by_cases eq:i=j <;> simp_all [scatterWord,List.count_cons,beq_iff_eq,eq,Ne.symm]

theorem exp_linear_iterate (c:ℂ) (d:ℕ) (z:ℂ) :
    iteratedDeriv d (fun t:ℂ=>Complex.exp (c*t)) z=c^d*Complex.exp (c*z) := by
  induction d generalizing z with
  | zero=>simp
  | succ d ih=>
    rw [iteratedDeriv_succ,funext ih,deriv_const_mul_field,(((hasDerivAt_id' z).const_mul c).cexp).deriv,pow_succ]
    ring

/-- A real word from the manuscript's signed Gaussian density equals the
complex curvature operator on the same shifted scatter monomial. -/
theorem orthant_word_matches_mark {p} (A:Matrix (Fin p) (Fin p) ℝ) (s t:Vec p)
    (z:Plane p) (w:List (Slot p)) {δ:ℝ≥0} (hδ:0<δ) (h1:(δ:ℝ)<1) {m:ℕ}
    (cap:(scatterWord w).length≤m) :
    let c:Fin p→ℂ := fun i=>((s i*t i:ℝ):ℂ)*z i
    cWord (fun v=>Complex.exp (∑i,z i*(v (.inl i):ℂ))*
        exactMark c (fun i=>(v (.inr i):ℂ))*symbolGen A z) w 0 =
      (symbolGen A z)*(∏ i,z i^(w.count (.inl i)))*
        sourceMarkSum (fun src=>∏i,(src i-c i/2)^(w.count (.inr i))) m (curvatureMultiCoeff c δ) := by
  intro c
  let f : Slot p→ℂ→ℂ := Sum.elim (fun i u=>Complex.exp (z i*u)) (fun i=>unitMark (c i))
  have rep : (fun v:Params p=>Complex.exp (∑i,z i*(v (.inl i):ℂ))*
      exactMark c (fun i=>(v (.inr i):ℂ))*symbolGen A z) =
      (fun v=>symbolGen A z*∏i,f i (v i:ℂ)) := by
    funext v;rw [Fintype.prod_sum_type,exactMark_separate,Complex.exp_sum];dsimp [f];ring
  have hf (i:Slot p) (u:ℂ) (hu:‖u‖<1):AnalyticAt ℂ (f i) u := by
    cases i with
    | inl i=>
      have H : Differentiable ℂ (f (.inl i)) := by dsimp [f];fun_prop
      exact H.analyticAt _
    | inr i=>exact unitMark_hol _ _ hu
  rw [rep,separated_cWord f hf (symbolGen A z) w 0 (by simp)]
  simp only [Fintype.prod_sum_type,
    Pi.zero_apply,Complex.ofReal_zero,f,Sum.elim_inl,Sum.elim_inr,exp_linear_iterate,mul_zero,Complex.exp_zero,mul_one]
  rw [←mul_assoc]
  congr 1
  simp_rw [←scatterWord_count]
  rw [mark_matches_exact c (scatterWord w) hδ h1 cap,show exactMark c=fun v=>∏i,unitMark (c i) (v i) from funext (exactMark_separate c),separated_partial]
  rfl

end SelfNormalized.OperatorCylinder
