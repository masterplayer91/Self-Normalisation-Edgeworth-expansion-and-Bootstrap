import EmpiricalSmallAtoms
open MeasureTheory Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalTube
open Experiments EmpiricalJitterRoot Specification
variable {n p:ℕ}[NeZero p]

private theorem raw_length (x:Fin n→ℝ){B:ℝ}(bp:0≤B)(hb:∀i,|x i|≤B):length x≤sqrt n*B:=by
  have h:=length_lipschitz x (fun _=>0) bp (fun i=>by simpa only [sub_zero] using hb i)
  have z:length (fun _:Fin n=>(0:ℝ))=0:=by simp [length]
  rwa [z,sub_zero,abs_of_nonneg (show 0≤length x from sqrt_nonneg _)] at h

/-- A finite-sample arbitrary-cutoff window bound, for the actual bootstrap
maximum, valid for discrete empirical laws. No information above the frequency
D occurs in the assumptions. The factor 2p allows both kinds of maximum. -/
theorem maximum_window (μ:Measure (Vec p))[IsProbabilityMeasure μ](s:Target)(hn:0<n)
    {b D ρ B h r δ t:ℝ}(bp:0<b)(Dlo:2*b≤D)(rlo:0≤ρ)(rhi:ρ<1)
    (gap:∀(j:Fin p)(u:Plane),b≤‖u‖→‖u‖≤D→‖charFun (liftLaw μ j) u‖≤ρ)
    (B0:0≤B)(bounded:∀ᵐ x ∂μ,‖x‖≤B)
    (hp:0<h)(rp:0<r)(dp:0≤δ)(width:δ*(sqrt n*B)+(|t|+2*(sqrt n*B))*h≤sqrt n*r):
    let V:=sqrt n*B
    let c:=(1-ρ^2)/(8*b^2)
    (Measure.pi (fun _:Fin n=>μ)).real {x:Rows n p| |maximum s x-t|≤δ} ≤
      2*p*(⌊V/h⌋₊+1:ℕ)*(exp 1*(r^2/c+exp (-c*(n*b^2))+2*exp (-(r^2/2)*(D*sqrt n)^2))):=by
  intro V c
  let L:=Measure.pi fun _:Fin n=>μ
  let f:=fun (v:ℝ)(j:Fin p)=>{x:Rows n p|length (fun i=>x i j)≤V ∧ |Deletion.root (fun i=>x i j)-v|≤δ}
  let E:={x:Rows n p| |maximum s x-t|≤δ}
  let Z:=(⌊V/h⌋₊+1:ℕ)*(exp 1*(r^2/c+exp (-c*(n*b^2))+2*exp (-(r^2/2)*(D*sqrt n)^2)))
  have good:∀ᵐ x ∂L,∀i:Fin n,‖x i‖≤B:=Filter.eventually_all.mpr (fun i=>(Measure.tendsto_eval_ae_ae (μ:=fun _:Fin n=>μ) (i:=i)).eventually bounded)
  have incl:∀ᵐ x ∂L,x∈E→x∈⋃j:Fin p,f t j∪f (-t) j:=by
    filter_upwards [good] with x hx
    intro h
    obtain ⟨j,_,att⟩:=Finset.exists_mem_eq_sup' (s:=univ) univ_nonempty (fun j=>coordScore s (component x j))
    have ll:length (fun i=>x i j)≤V:=raw_length _ B0 (fun i=>(show |x i j|≤‖x i‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (x i) j).trans (hx i))
    have obs:|coordScore s (component x j)-t|≤δ:=by change |maximum s x-t|≤δ at h;simpa only [←att] using h
    apply mem_iUnion.mpr ⟨j,?_⟩
    cases s with
    | upper =>exact Or.inl ⟨ll,obs⟩
    | absolute =>
      change |abs (component x j)-t|≤δ at obs
      by_cases pos:0≤component x j
      · rw [abs_of_nonneg pos] at obs;exact Or.inl ⟨ll,obs⟩
      · rw [abs_of_neg (lt_of_not_ge pos)] at obs
        right;refine ⟨ll,?_⟩
        change |component x j-(-t)|≤δ
        rw [show component x j-(-t)=-(-component x j-t) by ring,abs_neg];exact obs
  have sup(j:Fin p):L.real (f t j∪f (-t) j)≤Z+Z:=by
    apply (measureReal_union_le _ _).trans
    apply add_le_add
    · exact coordinate_atom μ j hn bp Dlo rlo rhi (gap j) hp rp dp width
    · apply coordinate_atom μ j hn bp Dlo rlo rhi (gap j) hp rp dp;simpa only [abs_neg] using width
  have u:=ENNReal.toReal_mono (measure_ne_top L _) (measure_mono_ae incl)
  change L.real E≤L.real (⋃j:Fin p,f t j∪f (-t) j) at u
  apply (u.trans (measureReal_iUnion_fintype_le _)).trans
  apply (sum_le_sum (s:=univ) (fun j _=>sup j)).trans_eq
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Z];ring

end SelfNormalized.EmpiricalTube
#print axioms SelfNormalized.EmpiricalTube.maximum_window
