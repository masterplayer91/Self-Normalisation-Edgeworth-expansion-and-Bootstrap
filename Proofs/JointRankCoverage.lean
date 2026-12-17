import JointRankFaces
open MeasureTheory Real Finset Set Filter
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalCube
private theorem splitlaw {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](m l:ℕ)(E:Set (Fin (m+l)→Ω)):
    (Measure.pi (fun _:Fin (m+l)=>μ)).real E=
      ((Measure.pi (fun _:Fin m=>μ)).prod (Measure.pi (fun _:Fin l=>μ))).real ((OrdinaryCLT.glue m l) ⁻¹' E):=by
  rw [←(OrdinaryCLT.glue_preserves μ m l).map_eq];simp only [Measure.real,MeasurableEquiv.map_apply]

set_option maxHeartbeats 1600000 in
theorem joint_rank_transfer (p:ℕ){κ K η B W H b ρ D:ℝ}
    (kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(dp:0≤D)(flag:Bool):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (X:Ω→Vec (p+1)),Measurable X→∀(a β:ℝ),
    let h:=(sqrt (n:ℝ))⁻¹;let r:=fun y=>1+‖X y‖;let P:=Measure.pi (fun _:Fin n=>μ)
    Integrable (fun y=>r y^4) μ→h^2≤β→h^2*(∫y,r y^4 ∂μ)≤β→
    populationFace μ X a h∈faceCenters (p+1) κ K η B W H→
    (∀j:Fin (p+1),∀t:ℝ,b≤|t|→|t|≤(n:ℝ)^2→‖Cramer.phi μ (fun y=>t*fittedScore flag μ X a h y j)‖≤ρ)→
    ∀(G:(Fin n→Ω)→Vec (p+1))(Z:Set (Fin n→Ω)),P.real Z≤D*β→
    (∀x,x∉Z→∀j,|G x j-correctedFace flag j (fullFaceState h X a x)|≤D*fourthWidth h r x)→
    |P.real {w|∀j,h*(∑i,X (w i) j)≤G w j}-P.real {w|∀j,h*(∑i,fittedScore flag μ X a h (w i) j)≤fittedCorner flag μ X a h j}|≤C*β:=by
  classical
  choose d C dpos cp cross using fun j:Fin (p+1)=>guarded_rank_crossing p (B:=B) (W:=W) (H:=H) kp Kp ep eu bp r0 r1 flag j
  let v:=fun j=>D+C j*(2+3*D)
  have vp(j):0≤v j:=add_nonneg dp (mul_nonneg (cp j).le (by linarith only [dp]))
  refine ⟨1+∑j,v j,add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg (fun j _=>vp j)),?_⟩
  filter_upwards [eventually_ge_atTop 2,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*b)] with n n2 nb
  intro Ω _ μ _ X xm a β h r P ri hb be face gap G Z bad fits
  obtain ⟨m,l,eqn,m0,l0,nh,ms,ls,_⟩:
      ∃m l:ℕ,m+l=n ∧ 0<m ∧ 0<l ∧ h^2*((m:ℝ)+l)=1 ∧
        1/2≤h*sqrt (m:ℝ) ∧ 1/2≤h*sqrt (l:ℝ) ∧ (m:ℝ)⁻¹+(l:ℝ)⁻¹≤8*(n:ℝ)⁻¹:=
      ⟨n/2,n-n/2,within_half n2⟩
  subst n
  let e:=OrdinaryCLT.glue (X:=Ω) m l
  let N:=m+l;let P₁:=Measure.pi (fun _:Fin m=>μ);let P₂:=Measure.pi (fun _:Fin l=>μ)
  have np:0<(N:ℝ):=by exact_mod_cast (show 0<N by dsimp [N];omega)
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have b0:= (sq_nonneg h).trans hb
  have n1:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by dsimp [N];omega)
  have bR:2*b≤(N:ℝ)^2:=by change 2*b≤(N:ℝ) at nb;nlinarith only [nb,mul_le_mul_of_nonneg_left n1 np.le]
  have fr(k:ℕ)(le:k≤N):(k:ℝ)^2≤2*(N:ℝ)^2:=by
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg k:0≤(k:ℝ)) (by exact_mod_cast le:(k:ℝ)≤N) 2,sq_nonneg (N:ℝ)]
  have xm4:Integrable (fun y=>‖X y‖^4) μ:=ri.mono' (xm.norm.pow_const 4).aestronglyMeasurable
    (ae_of_all _ (fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact pow_le_pow_left₀ (norm_nonneg _) (by dsimp only [r];linarith) 4))
  have x4: h^2*(∫y,‖X y‖^4 ∂μ)≤β:=(mul_le_mul_of_nonneg_left
    (integral_mono xm4 ri (fun y=>pow_le_pow_left₀ (norm_nonneg _) (by dsimp only [r];linarith) 4)) (sq_nonneg h)).trans be
  have rm:Measurable r:=measurable_const.add xm.norm
  have hr4:Integrable (fun y=>(h*r y)^4) μ:=by simpa only [mul_pow] using ri.const_mul (h^4)
  obtain ⟨wm,wp,wi,we⟩:=fourthWidth_formula μ m h r rm hr4
  obtain ⟨vm,vp₁,vi,ve⟩:=fourthWidth_formula μ l h r rm hr4
  let w₁:=fun z:Fin m→Ω=>D*fourthWidth h r z
  let w₂:=fun z:Fin l→Ω=>D*fourthWidth h r z
  have fb:(∫x,w₁ x ∂P₁)+(∫y,w₂ y ∂P₂)≤3*D*β:=by
    have hz:((m:ℝ)+l)*h^4=h^2:=by calc _=(h^2*((m:ℝ)+l))*h^2:=by ring
                                         _=_:=by rw [nh,one_mul]
    have hf:(∫y,(h*r y)^4 ∂μ)=h^4*(∫y,r y^4 ∂μ):=by simp_rw [mul_pow];rw [integral_const_mul]
    change (∫x,D*fourthWidth h r x ∂P₁)+(∫y,D*fourthWidth h r y ∂P₂)≤_
    rw [integral_const_mul,integral_const_mul,we,ve,hf]
    have eq:D*(h^2+m*(h^4*(∫y,r y^4 ∂μ)))+D*(h^2+l*(h^4*(∫y,r y^4 ∂μ)))=
      D*(2*h^2+h^2*(∫y,r y^4 ∂μ)):=by
      calc _=D*(2*h^2+(((m:ℝ)+l)*h^4)*(∫y,r y^4 ∂μ)):=by ring
           _=_:=by rw [hz]
    rw [eq];nlinarith only [mul_le_mul_of_nonneg_left hb dp,mul_le_mul_of_nonneg_left be dp]
  have bz:(P₁.prod P₂).real (e ⁻¹' Z)≤D*β:=(splitlaw μ m l Z).symm.le.trans bad
  have cj(j:Fin (p+1)):
      P.real ({z|G z j<h*(∑i,X (z i) j)}∆{z|fittedCorner flag μ X a h j<h*(∑i,fittedScore flag μ X a h (z i) j)})≤v j*β:=by
    have z:=cross j μ X xm xm4 m0 l0 a h ((N:ℝ)^2) hp nh ms ls bR (fr m (by dsimp [N];omega)) (fr l (by dsimp [N];omega))
      face (gap j) (e ⁻¹' Z) true (fun z=>G (e z) j) w₁ w₂ (wm.const_mul _) (vm.const_mul _)
      (wi.const_mul _) (vi.const_mul _) (fun x=>mul_nonneg dp (wp x)) (fun y=>mul_nonneg dp (vp₁ y))
      (by intro x y safe _ _ _
          have a:=fits (e (x,y)) safe j
          rw [state_glue] at a
          exact a.trans ((mul_le_mul_of_nonneg_left (fourthWidth_glue h r (x,y)) dp).trans_eq (mul_add ..)))
    let E:={z:Fin (m+l)→Ω|G z j<h*(∑i,X (z i) j)}
    let F:={z:Fin (m+l)→Ω|fittedCorner flag μ X a h j<h*(∑i,fittedScore flag μ X a h (z i) j)}
    have e1:e ⁻¹' E={w|G (e w) j<h*(∑i,X (w.1 i) j)+h*(∑i,X (w.2 i) j)}:=by
      ext w;change G (e w) j<h*(∑i,X (e w i) j) ↔ _;rw [OrdinaryCLT.sum_glue w (fun y=>X y j),mul_add];rfl
    have e2:e ⁻¹' F={w|fittedCorner flag μ X a h j<h*(∑i,fittedScore flag μ X a h (w.1 i) j)+h*(∑i,fittedScore flag μ X a h (w.2 i) j)}:=by
      ext w;change fittedCorner flag μ X a h j<h*(∑i,fittedScore flag μ X a h (e w i) j) ↔ _
      rw [OrdinaryCLT.sum_glue w (fun y=>fittedScore flag μ X a h y j),mul_add];rfl
    change P.real (E∆F)≤_
    rw [splitlaw μ m l (E∆F),Set.preimage_symmDiff,e1,e2]
    dsimp only [WildFourier.face,if_true] at z
    apply z.trans
    change _≤(D+C j*(2+3*D))*β
    have base:h^2*(1+∫y,‖X y‖^4 ∂μ)+(∫x,w₁ x ∂P₁)+(∫y,w₂ y ∂P₂)≤(2+3*D)*β:=by nlinarith only [fb,hb,x4]
    linarith only [bz,mul_le_mul_of_nonneg_left base (cp j).le]
  have joint:=joint_faces_bound P (fun j z=>h*(∑i,X (z i) j)) (fun j z=>h*(∑i,fittedScore flag μ X a h (z i) j))
    (fun j z=>G z j) (fun j _=>fittedCorner flag μ X a h j) (fun j=>v j*β) cj
  rw [←sum_mul] at joint
  exact joint.trans (by nlinarith only [b0])
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.joint_rank_transfer
