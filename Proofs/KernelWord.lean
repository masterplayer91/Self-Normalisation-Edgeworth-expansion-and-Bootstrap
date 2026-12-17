import CorrelatedGaussian
import MixedRecursion

open MeasureTheory ProbabilityTheory Set Real Filter Metric
open scoped BigOperators Topology Matrix
noncomputable section
namespace SelfNormalized.GrowingGaussian
open Specification OperatorCylinder

private theorem expEnvelope {p} {O:Set (Params p)} (ho:IsOpen O) {P:Params p→Vec p→ℝ}
    (hP:SP O P) (v:Params p) (hv:v∈O) (E:Params p→Vec p→ℝ) {c L:ℝ} (hc:0<c)
    (bound:∀ z∈O,∀ y,E z y≤L-c*qsize y) :
    ∃ b:Vec p→ℝ,Integrable b ∧ ∀ᶠ z in 𝓝 v,∀ y,‖P z y*exp (E z y)‖≤ b y := by
  obtain ⟨C,hC,near⟩:=hP.localBound ho v hv (c/2) (by linarith)
  refine ⟨fun y=>(C*exp L)*exp (-(c/2)*qsize y),(radial_integrable (c/2) (by linarith)).const_mul _,?_⟩
  filter_upwards [near,ho.mem_nhds hv] with z hz zo y
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_mul (hz y) (exp_le_exp.mpr (bound z zo y)) (exp_pos _).le (by positivity)).trans_eq
  calc _ = C*exp (c/2*qsize y+(L-c*qsize y)) := by rw [Real.exp_add];ring
       _ = _ := by rw [show c/2*qsize y+(L-c*qsize y)=L+(-(c/2)*qsize y) by ring,Real.exp_add];ring

/-- One Gaussian exponential majorant is enough for dominated differentiation
of every finite ordered word. The representing factor is a spatial
polynomial independent of the event. -/
theorem common_kernel_derivative {p} {O:Set (Params p)} (ho:IsOpen O)
    {P E:Params p→Vec p→ℝ} (hP:SP O P) (hE:SP O E)
    {c L:ℝ} (hc:0<c) (bound:∀ z∈O,∀ y,E z y≤L-c*qsize y)
    (F : Set (Vec p)→Params p→ℝ)
    (rep:∀ S,MeasurableSet S→∀ v∈O,F S v=∫ y in S,P v y*exp (E v y))
    (w:List (Slot p)) :
    ∃ Q,SP O Q ∧ ∀ v∈O, Integrable (fun y=>Q v y*exp (E v y)) ∧
      (∀ y,evalWord (fun z=>P z y*exp (E z y)) w v=Q v y*exp (E v y)) ∧
      ∀ S,MeasurableSet S→evalWord (F S) w v=∫ y in S,Q v y*exp (E v y) := by
  have integ {G} (hG:SP O G) (v:Params p) (hv:v∈O) : Integrable (fun y=>G v y*exp (E v y)) := by
    obtain ⟨b,ib,ne⟩:=expEnvelope ho hG v hv E hc bound
    exact ib.mono' ((hG.spatialMeas v).mul (hE.spatialMeas v).exp).aestronglyMeasurable
      (ae_of_all _ ne.self_of_nhds)
  induction w with
  | nil => exact ⟨P,hP,fun v hv=>⟨integ hP v hv,fun _=>rfl,fun S hs=>rep S hs v hv⟩⟩
  | cons j js ih =>
    obtain ⟨G,hG,base⟩:=ih
    obtain ⟨dG,hdG,difG⟩:=hG.along ho j
    obtain ⟨dE,hdE,difE⟩:=hE.along ho j
    let Q:=fun v y=>dG v y+G v y*dE v y
    have hQ : SP O Q := hdG.add (hG.mul hdE)
    refine ⟨Q,hQ,fun v hv=>⟨integ hQ v hv,?_⟩⟩
    let a:=move v j
    have atZero : a 0=v := by simp [a,move]
    have ca : Tendsto a (𝓝 0) (𝓝 v) := by rw [←atZero]; exact (move_diff v j 0).continuousAt.tendsto
    obtain ⟨b,hb,ne⟩:=expEnvelope ho hQ v hv E hc bound
    have good : ∀ᶠ t:ℝ in 𝓝 0, a t∈O ∧ ∀ y, ‖Q (a t) y*exp (E (a t) y)‖≤b y :=
      ca.eventually (Filter.Eventually.and (show ∀ᶠ z in 𝓝 v,z∈O from ho.mem_nhds hv) ne)
    obtain ⟨r,hr,sub⟩:=Metric.eventually_nhds_iff.mp good
    constructor
    · intro y
      have localEq : (fun t:ℝ=>evalWord (fun z=>P z y*exp (E z y)) js (Function.update v j (v j+t))) =ᶠ[𝓝 (0:ℝ)]
          fun t=>G (a t) y*exp (E (a t) y) := by
        filter_upwards [good] with t ht
        rw [update_move];exact (base _ ht.1).2.1 y
      change deriv _ 0=_
      rw [localEq.deriv_eq]
      have h:=(difG v 0 (by rwa [←atZero] at hv) y).mul (difE v 0 (by rwa [←atZero] at hv) y).exp
      change deriv (fun t=>G (move v j t) y*exp (E (move v j t) y)) 0=_
      rw [h.deriv]
      change dG (a 0) y*exp (E (a 0) y)+G (a 0) y*(exp (E (a 0) y)*dE (a 0) y)=_
      rw [atZero];dsimp [Q];ring
    intro S hs
    have bd : ∀ᵐ y ∂(volume.restrict S), ∀ t∈ball (0:ℝ) r, ‖Q (a t) y*exp (E (a t) y)‖≤b y :=
      ae_of_all _ (fun y t ht=>(sub ht).2 y)
    have diff : ∀ᵐ y ∂(volume.restrict S), ∀ t∈ball (0:ℝ) r, HasDerivAt
        (fun t=>G (a t) y*exp (E (a t) y)) (Q (a t) y*exp (E (a t) y)) t := by
      refine ae_of_all _ fun y t ht=>?_
      have e := (difG v t (sub ht).1 y).mul (difE v t (sub ht).1 y).exp
      convert e using 1; dsimp [Q,a]; ring
    have mm {g} (hg:SP O g) (t:ℝ) : Measurable (fun y=>g (a t) y*exp (E (a t) y)) :=
      (hg.spatialMeas _).mul (hE.spatialMeas _).exp
    have int0 : Integrable (fun y=>G (a 0) y*exp (E (a 0) y)) (volume.restrict S) := by
      rw [atZero];exact (base v hv).1.restrict
    have res := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hr
      (Eventually.of_forall fun t=>(mm hG t).aestronglyMeasurable) int0 (mm hQ 0).aestronglyMeasurable bd hb.restrict diff).2
    have congr : (fun t=>evalWord (F S) js (Function.update v j (v j+t))) =ᶠ[𝓝 (0:ℝ)]
        fun t=>∫y in S,G (a t) y*exp (E (a t) y) := by
      filter_upwards [good] with t ht
      rw [update_move];exact (base _ ht.1).2.2 S hs
    change deriv _ 0=_
    rw [congr.deriv_eq,res.deriv,atZero]


/-- The Euclidean density in the original manuscript admits differentiation
under the rectangle integral for every ordered word, at every interior
parameter. The integrand is the actual coordinate derivative of the
specified density kernel. -/
theorem boundary_word_integral {p:ℕ} (A H:Matrix (Fin p) (Fin p) ℝ)
    (inv:H*(A*A.transpose)=1) {l:ℝ} (hl:0<l)
    (lo:∀x:Vec p,l*qsize x≤GaussianOrthant.bil H x x)
    (w:List (Slot p)) {v:Params p} (hv:v∈box p) {B:Set (Vec p)} (hb:MeasurableSet B) :
    Integrable (fun y=>evalWord (fun z=>densityKernel H z y) w v) ∧
    evalWord (gaussianBoundary A B) w v=∫y in B,evalWord (fun z=>densityKernel H z y) w v := by
  obtain ⟨P,E,pP,pE,bd,den⟩:=source_kernel_chart H hl lo
  have rep (S:Set (Vec p)) (hs:MeasurableSet S) (z:Params p) (hz:z∈box p) :
      gaussianBoundary A S z=∫y in S,P z y*exp (E z y) := by
    simp_rw [den]
    rw [gaussian_boundary_density A H inv S hs]
    intro i
    have n : ‖z‖<1/2 := by simpa [box,mem_ball] using hz
    have b := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/2)).mp n.le (.inr i)
    rw [Real.norm_eq_abs] at b;linarith [(abs_le.mp b).1]
  obtain ⟨Q,hQ,pr⟩:=common_kernel_derivative (O:=box p) isOpen_ball pP pE
    (by linarith : 0<l/8) bd _ rep w
  obtain ⟨qi,qk,qb⟩:=pr v hv
  simp_rw [den] at qk
  simpa only [qk] using And.intro qi (qb B hb)

end SelfNormalized.GrowingGaussian
