import PhysicalPriceShell
import QuarticObservedSubfaces
open MeasureTheory Set Real Function Filter Metric
open scoped BigOperators NNReal ContDiff Classical Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OrdinaryCLT EmpiricalOrdinary EmpiricalOrdinary.AnyBand EmpiricalReservoir CubeDensityChart EmpiricalCube BootstrapInterpolation
open PolynomialBandShift (Frame)
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][FiniteDimensional ℝ Θ][CompleteSpace Θ][MeasurableSpace Θ][BorelSpace Θ]

private theorem width_global_lip {p k:ℕ}(w:EV k×Θ→Vec p)(wd:ContDiff ℝ 2 w){R:ℝ}(cut:∀v,R<‖v‖→∀j,w v j=1):
    ∃L:ℝ≥0,LipschitzWith L w:=by
  have cf:Continuous (fderiv ℝ w):=wd.continuous_fderiv (by norm_num)
  obtain ⟨J,jb⟩:=(isCompact_closedBall (0:EV k×Θ) R).exists_bound_of_continuousOn cf.continuousOn
  let L:ℝ≥0:=⟨max 0 J,le_max_left ..⟩
  refine ⟨L,lipschitzWith_of_nnnorm_fderiv_le (wd.differentiable (by norm_num)) ?_⟩
  intro x;by_cases h:‖x‖≤R
  · exact (jb x (by simpa [Metric.mem_closedBall,dist_eq_norm] using h)).trans (le_max_right ..)
  · have es:w=ᶠ[𝓝 x](fun _=>fun _=>1):=by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge h)] with y hy;exact funext (cut y hy)
    rw [es.fderiv_eq];simp [L]

def signedFace (positive:Bool)(u:ℝ):ℝ:=if positive then u else -u
def packedMargin {p k:ℕ}(F:Frame p k 4)(w:EV k×Θ→Vec p)(h:ℝ)(t:Θ)(j:Fin p)(sg:Bool)(x:EV k):ℝ:=
  signedFace sg (x (packedLin F j))-widthOnState F w h t x j

/-- In the fully observed quartic physical chart, the random sixth-moment
price shell costs O((1+pM)/n²) solely under the original finite frequency
window and polynomial moments. The level and numerator translations are
uniform. Each closed face can be used separately to bound a cube crossing. -/
theorem native_price_occupation {p k:ℕ}[NeZero k](F:Frame p k 4){b ρ R W:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(wp:0≤W)
    (j:Fin p)(sg:Bool)(w:EV k×Θ→Vec p)(wd:ContDiff ℝ 2 w)(cut:∀v,R<‖v‖→∀j,w v j=1):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop, ∀(m l:ℕ)[NeZero m][NeZero l],m+l=n→n≤4*m→n≤4*l→
    ∀(P:RowLaw p){M:ℝ},0≤M→standardRows P→momentBound P 6 M→localBand F P b ((n:ℝ)^9) ρ→∀t:Θ,∀a:EV k,
    let h:=(sqrt (n:ℝ))⁻¹
    (Measure.pi (fun _:Fin (m+l)=>(P:Measure (Vec p)))).real {x|
     |packedMargin F w h t j sg (a+∑i,physicalLift F h (x i))|≤W*sixthPrice x}≤C*(1+(p:ℝ)*M)/(n:ℝ)^2:=by
  let s:Fin p→Fin 3:=fun i=>if i=j then (if sg then 1 else 2) else 0
  obtain ⟨D,H,dp,hp,use⟩:=object_subface_regular F 1 (by decide) bp r0 r1 s w wd cut
  obtain ⟨L,lip⟩:=width_global_lip w wd cut
  let K:=1+16*H*W+(4+4*H)*(D+1)
  refine ⟨K,by dsimp only [K];positivity,?_⟩
  filter_upwards [use,eventually_ge_atTop (1:ℕ),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((2*((L:ℝ)+1))^2)] with n run n₁ large
  intro m l _ _ eq mm ll P M mp std mom band t a h
  have np:0<(n:ℝ):=by exact_mod_cast Nat.zero_lt_of_lt n₁
  have n1:1≤(n:ℝ):=by exact_mod_cast n₁
  have hh:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have hs:(L:ℝ)*h≤1/2:=by
    have su:2*((L:ℝ)+1)≤sqrt (n:ℝ):=le_sqrt_of_sq_le large
    change (L:ℝ)*(sqrt (n:ℝ))⁻¹≤1/2
    rw [←div_eq_mul_inv,div_le_iff₀ (sqrt_pos.mpr np)];linarith only [su]
  let d:=fun i=>PolynomialBandShift.deg (F.ex i)
  let z:=packedLin F j
  let v:EV k:=EuclideanSpace.single z (if sg then 1 else -1)
  have absS:|(if sg then 1 else -1:ℝ)|=1:=by cases sg <;>norm_num
  have vn:‖v‖≤1:=by simp [v,Real.norm_eq_abs,absS]
  have vv:v z=(if sg then 1 else -1:ℝ):=by simp [v,EuclideanSpace.single_apply]
  have qv:qfitLoad d h v=h • v:=by
    ext i;change (if d i=1 then h else 1)*v i=h*v i
    by_cases zi:z=i
    · subst i;rw [show d z=1 from packed_linear_degree F j,if_pos rfl]
    · simp [v,EuclideanSpace.single_apply,zi,Ne.symm zi]
  let G:=packedMargin F w h t j sg
  have gm:Measurable G:=by
    have mw:Measurable (fun x=>widthOnState F w h t x j):=(measurable_pi_apply j).comp (width_meas F wd.continuous.measurable h t)
    have mlin:= (EuclideanSpace.proj (𝕜:=ℝ) (packedLin F j)).continuous.measurable
    cases sg
    · exact mlin.neg.sub mw
    · exact mlin.sub mw
  have gd(x:EV k)(u:ℝ)(up:0≤u):G x+u/2≤G (x+u • v):=by
    let A:=qfitLoad d h
    have width:=lip.dist_le_mul (A (x+u • v),t) (A x,t)
    have coord:|w (A (x+u • v),t) j-w (A x,t) j|≤dist (w (A (x+u • v),t)) (w (A x,t)):=
      norm_le_pi_norm (w (A (x+u • v),t)-w (A x,t)) j
    have dd:dist (A (x+u • v),t) (A x,t)≤u*h:=by
      rw [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg),dist_eq_norm,map_add,map_smul,add_sub_cancel_left]
      change ‖u • qfitLoad d h v‖≤u*h
      rw [qv,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg up,abs_of_pos hh]
      simpa using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vn hh.le) up
    have we:=coord.trans (width.trans (mul_le_mul_of_nonneg_left dd L.coe_nonneg))
    have uu:=mul_le_mul_of_nonneg_left hs up
    have dif:signedFace sg ((x+u • v) z)=signedFace sg (x z)+u:=by
      change signedFace sg (x z+u*v z)=_
      rw [vv];cases sg <;>simp [signedFace] <;>ring
    change signedFace sg (x z)-w (A x,t) j+u/2≤signedFace sg ((x+u • v) z)-w (A (x+u • v),t) j
    rw [dif];nlinarith only [(abs_le.mp we).2,uu,mul_left_comm (L:ℝ) u h]
  let S:={x:EV k|G x≤0}
  have same:cubePiece (faceCoordinates F) (widthOnState F w h t) s=S:=by
    ext x
    change (∀i,sideInequality (s i) ((faceCoordinates F x) i) (widthOnState F w h t x i)) ↔ G x≤0
    constructor
    · intro v;have out:=v j
      cases sg <;> simpa [G,packedMargin,signedFace,s,sideInequality,faceCoordinates,sub_nonpos] using out
    · intro out i;by_cases eq:i=j
      · subst i;cases sg <;>simpa [G,packedMargin,signedFace,s,sideInequality,faceCoordinates,sub_nonpos] using out
      · simp [s,eq,sideInequality]
  let ε:=(D+1)/(n:ℝ)^2
  have ep:0<ε:=div_pos (by linarith only [dp]) (sq_pos_of_pos np)
  have scale:D/(n:ℝ)^6≤ε:=by
    have pow:(n:ℝ)^2≤(n:ℝ)^6:=pow_le_pow_right₀ n1 (by norm_num)
    exact (div_le_div_of_nonneg_left dp (sq_pos_of_pos np) pow).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  have useReg(q:ℕ)(qq:q∈({m,l}:Finset ℕ)):RegularApprox 1 ε H ((step (packedLaw F P h))^[q] (indicatorTest S (measurableSet_le gm measurable_const))):=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at qq
    have cert:=run q (by rcases qq with rfl|rfl <;>assumption) (by rcases qq with rfl|rfl <;>omega) P std band t
    change RegularApprox 1 (D/(n:ℝ)^6) H ((step _)^[q] (indicatorTest _ _)) at cert
    have seteq : ∀(S T:Set (EV k))(ms:MeasurableSet S)(mt:MeasurableSet T),S=T→indicatorTest S ms=indicatorTest T mt:=by intro S T ms mt e;subst T;rfl
    rw [seteq _ _ _ (measurableSet_le gm measurable_const) same] at cert
    obtain ⟨f,near,sm,der⟩:=cert
    exact ⟨f,fun y=>(near y).trans scale,sm,der⟩
  have z' := physical_price_shell (m:=m) (k:=l) P (physicalLift F h) (physicalLift_meas F h)
    mom hp ep wp 1 (by decide) G gm v vn gd useReg a
  apply z'.trans
  rw [eq]
  have v2:0≤(p:ℝ)*M:=mul_nonneg (Nat.cast_nonneg _) mp
  dsimp only [ε,K];rw [←mul_div_assoc,←add_div];apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [v2,dp,hp,mul_nonneg (show 0≤(4+4*H)*(D+1) by positivity) v2]
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.native_price_occupation
