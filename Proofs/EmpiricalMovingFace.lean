import ComponentVariance
import FaceFloor
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TrueBoundedComponent
open PolynomialBandShift EmpiricalFrequency EmpiricalMarks FittedTaylor

/-- Uniform moving fitted face for actual empirical windows. For both
resampling generations the same good event from two_generation_component
supplies the displayed goodSample. In each group only the retained original
indices are drawn; the additive base u is arbitrary. -/
theorem empirical_moving_face {p k d:ℕ}(F:Frame p k d)(K D:ℝ):
    ∃V₀:ℝ,0≤V₀ ∧ ∀{N n:ℕ}(data:Fin N→V p)(hN:0<N)(hn:0<n)
      (b R ρ θ:ℝ)(bp:0<b)(bR:8*b≤R)(r0:0≤ρ)(r1:ρ<1)(θ1:θ≤1)
      (NR:(n:ℝ)^2≤R)(good:goodSample F K D b R ρ θ data)(center:V p),‖center‖≤D →
      ∀(α:V k),‖α‖=1 →
      ∀(G:V k→ℝ)(L:V k→(V k→L[ℝ]ℝ))(B:V k→(V k→L[ℝ](V k→L[ℝ]ℝ))),
      (∀w,HasFDerivAt G (L w) w) → (∀w,HasFDerivAt L (B w) w) →
      ∀(u:V k),‖L u‖≤sqrt (n:ℝ)/2 →
      ∀(H z:ℝ),0≤H → (∀s,‖B s‖≤H) → 0≤z →
      let nz:=retained_nonempty K data hN (good.1.trans_le θ1)
      let Q:=retainedLaw K data nz
      let P:=Measure.pi (fun _:Fin n=>Q)
      let v:=fun i a=>features F i (data a+center)
      let y:=fun a=>∑i,α i*v i a
      let s:=fun i a=>v i a-∫x,v i x ∂Q
      let c:=(1-ρ^2)/(8*(2*b)^2)
      let T:=Real.exp (1/2)*(Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/c)
      ∀(ω:(Fin n→Fin N)→ℝ),Measurable ω → Integrable ω P → (∀x,0≤ω x) →
      (P.prod P).real {a:(Fin n→Fin N)×(Fin n→Fin N) |
        |(numerator y a.1+numerator y a.2)/2-
          G (u+(fun j=>(meanMark (s j) a.1+meanMark (s j) a.2)/2))|≤ z+ω a.1+ω a.2}≤
        2*(T*(2*z+4*(∫x,ω x ∂P))+
          (T*(2*H*(k:ℝ)*V₀+1)+Real.exp (1/2)*((c*(2*b)^2)⁻¹+2*Real.exp 8))/(n:ℝ)):=by
  obtain ⟨V₀,Vp,mom⟩:=centered_mark_moments F K D
  refine ⟨V₀,Vp,?_⟩
  intro N n data hN hn b R ρ θ bp bR r0 r1 θ1 NR good center cd α α1 G L B hG hL u un H z Hp Hb zp nz Q P v y s c T ω wm wi wp
  have ms:=mom data nz center cd
  have gap:=retained_lift_gap F K D b R ρ θ data hN θ1 good center cd
  let m:=fun i=>∫a,v i a ∂Q
  have n0:0<(n:ℝ):=by exact_mod_cast hn
  have cp:0<c:=by
    dsimp only [c]
    apply div_pos _ (by positivity)
    nlinarith only [mul_pos (sub_pos.mpr r1) (by linarith : 0<1+ρ)]
  have tp:0≤T:=by dsimp [T];positivity
  have est:=iid_smooth_face Q hn v (fun _=>measurable_of_finite _) m α α1 (fun i=>(ms i).1)
    (fun i=>(ms i).2.1) G L B hG hL u un H z Hp Hb zp ω wm wi wp (1/(n:ℝ)) b R ρ
    (by positivity) bp bR r0 r1 gap
  apply est.trans
  have sum: (∑j,(∫a,(s j a)^2 ∂Q)/(n:ℝ))≤(k:ℝ)*V₀/(n:ℝ):=by
    rw [←Finset.sum_div]
    apply div_le_div_of_nonneg_right _ n0.le
    have h:=Finset.sum_le_sum (s:=univ) (fun i _=>(ms i).2.2)
    simpa [s,v,Q] using h
  have floor:=face_floor n hn c b R cp bp NR
  have left:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sum
    (mul_nonneg (by norm_num : (0:ℝ)≤2) Hp)) tp
  have right:=mul_le_mul_of_nonneg_left floor (Real.exp_pos (1/2)).le
  dsimp only at *
  change 2*(T*((2*z+4*(∫x,ω x ∂P)+2*H*(∑i,(∫a,(s i a)^2 ∂Q)/(n:ℝ)))+1/(n:ℝ))+
    Real.exp (1/2)*(Real.exp (-c*((n:ℝ)*(2*b)^2))+2*Real.exp 8/Real.exp (4*((1/(n:ℝ))*((R/2)*Real.sqrt n)))))≤_
  simp only [div_eq_mul_inv] at left right ⊢
  linear_combination (norm:=ring_nf) 2*left+2*right
  simp [mul_comm]
end SelfNormalized.TrueBoundedComponent
