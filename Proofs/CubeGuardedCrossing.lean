import CubeFourthFoldBudget
import FittedCubeAssembly
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification CubeDensityChart ShiftedInversion
open PolynomialBandShift (Frame)

def fullScatter {Ω p n}(h:ℝ)(X:Ω→V p)(z:Fin n→Ω):Entries p:=
    fun i j=>h^2*∑k,X (z k) i*X (z k) j

def fullMean {Ω p n}(h:ℝ)(X:Ω→V p)(z:Fin n→Ω):V p:=
    fun i=>h^2*∑k,X (z k) i

def faceGrad {p}(s:Model p)(j:Fin p):FaceSpace p→L[ℝ]ℝ:=fderiv ℝ (fittedGaussianFace j) (faceBase s)

private theorem split_measure {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](m l:ℕ)(D:Set (Fin (m+l)→Ω)):
    (Measure.pi (fun _:Fin (m+l)=>μ)).real D =
    ((Measure.pi (fun _:Fin m=>μ)).prod (Measure.pi (fun _:Fin l=>μ))).real ((OrdinaryCLT.glue m l) ⁻¹' D):=by
  rw [←(OrdinaryCLT.glue_preserves μ m l).map_eq]
  simp only [Measure.real,MeasurableEquiv.map_apply]

theorem fitted_scalar_window {Ω:Type*}[MeasurableSpace Ω]{p q n:ℕ}(μ:Measure Ω)(X:Ω→V p)(r:Ω→ℝ)
    (A:Matrix (Fin p) (Fin p) ℝ)(F:Frame p q 2){B M U b ρ κ K β H:ℝ}
    (z:RawTrialModel (n:=n) μ X r A F B M U b ρ κ K β)(j:Fin p)(L:FaceSpace p→L[ℝ]ℝ)
    {sg:ℝ}(su:|sg|=1)(H0:0≤H)(lu:‖L‖≤H)(small:(sqrt (n:ℝ))⁻¹*((p:ℝ)^2*H)≤1/2):
    ∀v:ℝ,2*b≤|v|→|v|≤maxFreq n p→
    ‖Cramer.phi μ (fun y=>v*(sg*X y j-(sqrt (n:ℝ))⁻¹*L (marker X (A*A.transpose) y)))‖≤ρ:=by
  let ι:Fin 1↪Fin p:=⟨fun _=>j,fun _ _ _=>Subsingleton.elim ..⟩
  intro v vl vh
  let u:V 1:=fun _=>v
  have uv:‖u‖=|v|:=by simp [u,pi_norm_const,Real.norm_eq_abs]
  have w:=actual_quadratic_row_gap (h:=(sqrt (n:ℝ))⁻¹) μ F (by decide) X (A*A.transpose) ι (fun _=>sg) (fun _=>L) H0 (fun _=>lu) (fun _=>su)
    (by simpa only [abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg (n:ℝ))),Nat.cast_one,mul_one] using small) z.window u
    (uv.ge.trans' vl) (by rw [uv,show 2*maxFreq n p/2=maxFreq n p by ring];exact vh)
  change ‖Cramer.phi μ (fun y=>∑i:Fin 1,u i*(sg*X y (ι i)-(sqrt (n:ℝ))⁻¹*L (marker X (A*A.transpose) y)))‖≤ρ at w
  simpa only [Fin.sum_univ_one,u,ι,Function.Embedding.coeFn_mk] using w

/-- Replace the observed face by its quadratic affine approximation on the full
sample. The supplied exceptional set is charged once, regardless of its
dependence on the test statistic and its critical value. -/
theorem guarded_scalar_crossing (p:ℕ){v κ K η B₀ B M U b ρ D:ℝ}(vp:0<v)(kp:0<κ)(Kp:0<K)(ep:0<η)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1)(dp:0≤D)(j:Fin (p+1)):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V (p+1))(r:Ω→ℝ)(A:Matrix (Fin (p+1)) (Fin (p+1)) ℝ){q:ℕ}(F:Frame (p+1) q 2){β a:ℝ},
    RawTrialModel (n:=n) μ X r A F B M U b ρ κ K β→
    let s:Model (p+1):=(fun i j=>A i j,fun i j=>(A*A.transpose) i j,a)
    let h:=(sqrt (n:ℝ))⁻¹;let P:=Measure.pi (fun _:Fin n=>μ)
    s∈scatterClass (p+1) v κ K η B₀→∀(G:(Fin n→Ω)→V (p+1))(Z:Set (Fin n→Ω)),P.real Z≤D*β→
    (∀x,x∉Z→|G x j-fittedGaussianFace j (fullScatter h X x,fullMean h X x,a)|≤D*fourthWidth h r x)→
    ∀sg:ℝ,|sg|=1→ P.real ({x|G x j<sg*trialNumerator h X x j} ∆
      fittedAffineFace h (factorRadius A a) X (A*A.transpose) (faceGrad s) j sg)≤C*β:=by
  classical
  obtain ⟨δ,J,C,δp,J0,cp,phys⟩:=physical_fitted_crossing p (B:=B₀) (b:=2*b) vp kp Kp ep (by positivity) r0 r1 j
  obtain ⟨_,H,_,H0,diff⟩:=fitted_gaussian_face_taylor p (B:=B₀) vp kp Kp ep j
  let V₀:=(numMarks (p+1):ℝ)*(1+U)^2
  have V0:0≤V₀:=by dsimp [V₀];positivity
  let H₁:=((p+1:ℕ):ℝ)^2*H
  refine ⟨1+D+4*V₀/δ^2+2*C*(2*J*V₀+3*D+8),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((2*H₁)^2),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4*b)] with n n2 nH nb
  intro Ω _ μ _ X r A q F β a model s h P hs G Z Zb cap sg sgu
  obtain ⟨m,l,mn,m0,l0,nh,ms,ls,nib⟩:
      ∃m l:ℕ,m+l=n ∧ 0<m ∧ 0<l ∧ h^2*((m:ℝ)+l)=1 ∧
        1/2≤h*sqrt (m:ℝ) ∧ 1/2≤h*sqrt (l:ℝ) ∧ (m:ℝ)⁻¹+(l:ℝ)⁻¹≤8*(n:ℝ)⁻¹:=
    ⟨n/2,n-n/2,within_half n2⟩
  subst n
  let N:=m+l
  have npos:0<(N:ℝ):=by exact_mod_cast (show 0<N by dsimp [N];omega)
  have np:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by dsimp [N];omega)
  have nR:(m:ℝ)+l=(N:ℝ):=by simp [N]
  have hsq:h^2=(N:ℝ)⁻¹:=by dsimp only [h,N];rw [inv_pow,sq_sqrt (Nat.cast_nonneg _)]
  have small:h*H₁≤1/2:=by
    have h1:2*H₁≤sqrt (N:ℝ):=le_sqrt_of_sq_le nH
    change (sqrt (N:ℝ))⁻¹*H₁≤1/2;rw [←div_eq_inv_mul,div_le_iff₀ (sqrt_pos.mpr npos)];linarith
  let L:=faceGrad s j
  have lu:‖L‖≤H:=(diff s hs).1
  have gw:=fitted_scalar_window μ X r A F model j L sgu H0 lu small
  have gap(t:ℝ)(lo:2*b≤|t|)(hi:|t|≤(N:ℝ)^2):
      ‖Cramer.phi μ (fun y=>t*(sg*X y j-h*L (marker X (A*A.transpose) y)))‖≤ρ:=by
    apply gw t lo (hi.trans _);unfold maxFreq
    rw [←rpow_natCast];apply rpow_le_rpow_of_exponent_le np;push_cast;linarith [(Nat.cast_nonneg p:0≤(p:ℝ))]
  have bR:2*(2*b)≤(N:ℝ)^2:=by nlinarith only [nb,mul_le_mul_of_nonneg_left np npos.le]
  have less(k:ℕ)(hk:k≤N):(k:ℝ)^2≤2*(N:ℝ)^2:=by
    have kN:(k:ℝ)≤(N:ℝ):=by exact_mod_cast hk
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg k:0≤(k:ℝ)) kN 2,sq_nonneg (N:ℝ)]
  let e:=OrdinaryCLT.glue (X:=Ω) m l
  let P₁:=Measure.pi (fun _:Fin m=>μ)
  let P₂:=Measure.pi (fun _:Fin l=>μ)
  let gt:=fun w:(Fin m→Ω)×(Fin l→Ω)=>fittedGaussianFace j (rawScatter h X w.1 w.2,rawMean h X w.1 w.2,a)
  let cut:=fun w=>if e w∈Z then gt w else G (e w) j
  let w₁:=fun x:Fin m→Ω=>D*fourthWidth h r x
  let w₂:=fun x:Fin l→Ω=>D*fourthWidth h r x
  have intR:=model_integrable_fourth μ X r A F model
  obtain ⟨am,ap,ai,ae⟩:=fourthWidth_formula μ m h r model.rm intR
  obtain ⟨bm,bp₁,bi,be⟩:=fourthWidth_formula μ l h r model.rm intR
  have sgp(w):fullScatter h X (e w)=rawScatter h X w.1 w.2:=by
    funext i k;unfold fullScatter rawScatter;rw [OrdinaryCLT.sum_glue w (fun y=>X y i*X y k)]
  have mnp(w):fullMean h X (e w)=rawMean h X w.1 w.2:=by
    funext i;unfold fullMean rawMean;rw [OrdinaryCLT.sum_glue w (fun y=>X y i)]
  have cb(x:Fin m→Ω)(y:Fin l→Ω):
      |cut (x,y)-gt (x,y)|≤w₁ x+w₂ y:=by
    by_cases ez:e (x,y)∈Z
    · simp only [cut,if_pos ez,sub_self,abs_zero];exact add_nonneg (mul_nonneg dp (ap _)) (mul_nonneg dp (bp₁ _))
    · have g:=cap _ ez;rw [sgp,mnp] at g
      simp only [cut,if_neg ez]
      exact g.trans ((mul_le_mul_of_nonneg_left (fourthWidth_glue h r (x,y)) dp).trans_eq (mul_add ..))
  have w:=phys s hs μ X model.xm model.fourth model.centered model.gram m0 l0 h ((N:ℝ)^2) sg true
    nh ms ls bR (less m (by dsimp [N];omega)) (less l (by dsimp [N];omega)) gap cut w₁ w₂
    (am.const_mul _) (bm.const_mul _) (ai.const_mul _) (bi.const_mul _)
    (fun x=>mul_nonneg dp (ap x)) (fun y=>mul_nonneg dp (bp₁ y)) (fun x y _=>cb x y)
  let f:=fun y=>sg*X y j-h*L (marker X (A*A.transpose) y)
  let e₁:={x:Fin (m+l)→Ω|G x j<sg*trialNumerator h X x j}
  let e₂:=fittedAffineFace (n:=m+l) h (factorRadius A a) X (A*A.transpose) (faceGrad s) j sg
  let f₁:={z:(Fin m→Ω)×(Fin l→Ω)|cut z<h*(∑i,sg*X (z.1 i) j)+h*(∑i,sg*X (z.2 i) j)}
  let f₂:={z:(Fin m→Ω)×(Fin l→Ω)|factorRadius A a<h*(∑i,f (z.1 i))+h*(∑i,f (z.2 i))}
  have inx:e ⁻¹' (e₁∆e₂) ⊆ e ⁻¹' Z ∪ (f₁∆f₂):=by
    intro z hz;by_cases zz:e z∈Z
    · exact Or.inl zz
    right
    have qa:(e z∈e₁)↔z∈f₁:=by
      change (G (e z) j<sg*(h*∑i,X (e z i) j))↔cut z<_
      simp only [cut,if_neg zz,←Finset.mul_sum]
      rw [OrdinaryCLT.sum_glue z (fun y=>X y j)]
      rw [show sg*(h*((∑i,X (z.1 i) j)+(∑i,X (z.2 i) j)))=
        h*(sg*∑i,X (z.1 i) j)+h*(sg*∑i,X (z.2 i) j) by ring]
    have qb:(e z∈e₂)↔z∈f₂:=by
      change (factorRadius A a<h*∑i,f (e z i))↔_
      rw [OrdinaryCLT.sum_glue z f,mul_add];rfl
    change (e z∈e₁ ∧ e z∉e₂) ∨ (e z∈e₂ ∧ e z∉e₁) at hz
    change (z∈f₁ ∧ z∉f₂) ∨ (z∈f₂ ∧ z∉f₁)
    rwa [←qa,←qb]
  let V:=h^4*((m:ℝ)+l)*∑i,∫x,(markRows X (A*A.transpose) x i)^2 ∂μ
  have wij: (P₁.prod P₂).real (f₁∆f₂)≤
      4*V/δ^2+2*C*(2*J*V+(∫x,w₁ x ∂P₁)+(∫y,w₂ y ∂P₂)+(m:ℝ)⁻¹+(l:ℝ)⁻¹):=by
    simpa only [WildFourier.face,if_true,show s.2.1 j j=1 from model.diag j,sqrt_one,one_mul] using w
  have vb:V≤V₀*β:=by dsimp only [V];rw [nR];exact model_mark_variance μ X r A F model
  have intb:(∫x,w₁ x ∂P₁)+(∫y,w₂ y ∂P₂)≤3*D*β:=by
    dsimp only [w₁,w₂,P₁,P₂];rw [integral_const_mul,integral_const_mul,ae,be]
    have kd:=model.kurtosis
    change (N:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β at kd
    have mb:(m:ℝ)*(∫x,(h*r x)^4 ∂μ)+(l:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β:=by rw [←add_mul,nR];exact kd
    nlinarith only [mul_le_mul_of_nonneg_left mb dp,mul_le_mul_of_nonneg_left (hsq.le.trans model.positive) dp]
  have nib':(m:ℝ)⁻¹+(l:ℝ)⁻¹≤8*β:=nib.trans (mul_le_mul_of_nonneg_left model.positive (by norm_num))
  change P.real (e₁∆e₂)≤_
  rw [split_measure μ m l (e₁∆e₂)]
  apply (measureReal_mono inx).trans ((measureReal_union_le ..).trans _)
  change (P₁.prod P₂).real (e ⁻¹' Z)+(P₁.prod P₂).real (f₁∆f₂)≤_
  have zb:(P₁.prod P₂).real (e ⁻¹' Z)≤D*β:=(split_measure μ m l Z).ge.trans Zb
  apply (add_le_add zb wij).trans
  have β0:0≤β:=(inv_nonneg.mpr npos.le).trans model.positive
  have dv:4*V/δ^2≤4*(V₀*β)/δ^2:=div_le_div_of_nonneg_right (by linarith only [vb]) (sq_nonneg _)
  have inb:2*J*V+(∫x,w₁ x ∂P₁)+(∫y,w₂ y ∂P₂)+(m:ℝ)⁻¹+(l:ℝ)⁻¹≤ (2*J*V₀+3*D+8)*β:=by
    nlinarith only [mul_le_mul_of_nonneg_left vb (by positivity:0≤2*J),intb,nib']
  have cx:=mul_le_mul_of_nonneg_left inb (by positivity:0≤2*C)
  calc _ ≤ D*β+(4*(V₀*β)/δ^2+2*C*((2*J*V₀+3*D+8)*β)):=by linarith only [dv,cx]
       _ ≤ _ := by rw [div_eq_mul_inv,div_eq_mul_inv];nlinarith only [β0]
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.guarded_scalar_crossing
