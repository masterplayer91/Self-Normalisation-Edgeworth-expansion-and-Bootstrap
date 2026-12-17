import PackedSquareMarks
open MeasureTheory ProbabilityTheory Real Metric Finset Set
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalCube
open CubeDensityChart Experiments Specification ShiftedInversion

def rawScatter {Ω:Type*}{p m l:ℕ}(h:ℝ)(X:Ω→Vec p)(x:Fin m→Ω)(y:Fin l→Ω):Entries p:=
  fun i j=>h^2*((∑a,X (x a) i*X (x a) j)+(∑a,X (y a) i*X (y a) j))

def rawMean {Ω:Type*}{p m l:ℕ}(h:ℝ)(X:Ω→Vec p)(x:Fin m→Ω)(y:Fin l→Ω):Vec p:=
  fun j=>h^2*((∑a,X (x a) j)+(∑a,X (y a) j))

theorem fitted_inputs {Ω:Type*}{p m l:ℕ}(h:ℝ)(nh:h^2*((m:ℝ)+l)=1)
    (X:Ω→Vec p)(s:Model p)(x:Fin m→Ω)(y:Fin l→Ω):
    let Y:=markRows X s.2.1;let q:=blockMark h Y x+blockMark h Y y
    faceBase s+(unpackMat q,unpackVec q,0)=(rawScatter h X x y,rawMean h X x y,s.2.2):=by
  intro Y q
  apply Prod.ext
  · funext i j
    have eq: h^2*((m:ℝ)+l)*s.2.1 i j=s.2.1 i j:=by rw [nh,one_mul]
    simp only [faceBase,q,unpackMat,blockMark,Y,markRows,Prod.fst_add,Pi.add_apply,Equiv.symm_apply_apply,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,rawScatter]
    linarith only [eq]
  · apply Prod.ext
    · funext i;simp [faceBase,q,unpackVec,blockMark,Y,markRows,rawMean,mul_add]
    · simp [faceBase]

private theorem decision_cross {Ω:Type*}(x:Ω)(z t A y:ℝ)(s:Bool)
    (hn:(WildFourier.face s t z ∧ ¬WildFourier.face s A y) ∨ (WildFourier.face s A y ∧ ¬WildFourier.face s t z)):
    |y-A|≤|t-z+(y-A)|:=by
  cases s <;> simp only [WildFourier.face,Bool.false_eq_true,if_false,if_true,not_le,not_lt] at hn <;>
    rcases hn with ⟨b,c⟩|⟨b,c⟩ <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (t-z+(y-A)),neg_le_abs (t-z+(y-A))]

/-- Physical crossing bound at the random sample scatter and sample mean.
On neither side is the fitted radius independent of the tested numerator.
The width may be taken zero for a Gaussian critical value or random for an
empirical lower quantile. -/
theorem physical_fitted_crossing (p:ℕ){v κ K η B b ρ:ℝ}(vp:0<v)(kp:0<κ)(Kp:0<K)(ep:0<η)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1)(j:Fin (p+1)):
    ∃δ H C:ℝ,0<δ ∧ 0≤H ∧ 0<C ∧ ∀s∈scatterClass (p+1) v κ K η B,
    ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→Vec (p+1))(xm:Measurable X)(x4:∀i,MemLp (fun y=>X y i) 4 μ)
    (ex:∀i,∫x,X x i ∂μ=0)(es:∀i j,∫x,X x i*X x j ∂μ=s.2.1 i j)
    {m l:ℕ}(hm:0<m)(hl:0<l)(h R sg:ℝ)(strict:Bool),
    let P:=Measure.pi (fun _:Fin m=>μ);let Q:=Measure.pi (fun _:Fin l=>μ)
    let Y:=markRows X s.2.1;let L:=fderiv ℝ (fittedGaussianFace j) (faceBase s)
    let f:=fun z=>sg*X z j-h*L (squarePart (Y z))
    let u:=fun (x:Fin m→Ω)(y:Fin l→Ω)=>h*(∑i,sg*X (x i) j)+h*(∑i,sg*X (y i) j)
    let z:=fun (x:Fin m→Ω)(y:Fin l→Ω)=>h*(∑i,f (x i))+h*(∑i,f (y i))
    let a:=sqrt (s.2.1 j j)*factorRadius (Matrix.of s.1) s.2.2
    let V:=h^4*((m:ℝ)+l)*∑i,∫x,(Y x i)^2 ∂μ
    (h^2*((m:ℝ)+l)=1)→(1/2≤h*sqrt (m:ℝ))→(1/2≤h*sqrt (l:ℝ))→2*b≤R→(m:ℝ)^2≤2*R→(l:ℝ)^2≤2*R→
    (∀t:ℝ,b≤|t|→|t|≤R→‖Cramer.phi μ (fun y=>t*f y)‖≤ρ)→
    ∀(cut:(Fin m→Ω)×(Fin l→Ω)→ℝ)(wx:(Fin m→Ω)→ℝ)(wy:(Fin l→Ω)→ℝ),
    Measurable wx→Measurable wy→Integrable wx P→Integrable wy Q→(∀x,0≤wx x)→(∀y,0≤wy y)→
    (∀x y,let q:=blockMark h Y x+blockMark h Y y
      (∑j,(q j)^2)≤δ^2→|cut (x,y)-fittedGaussianFace j (rawScatter h X x y,rawMean h X x y,s.2.2)|≤wx x+wy y)→
    (P.prod Q).real ({w|WildFourier.face strict (cut w) (u w.1 w.2)}∆{w|WildFourier.face strict a (z w.1 w.2)})≤
      4*V/δ^2+2*C*(2*H*V+(∫x,wx x ∂P)+(∫y,wy y ∂Q)+(m:ℝ)⁻¹+(l:ℝ)⁻¹):=by
  obtain ⟨δ,H,dp,hp,smooth⟩:=fitted_gaussian_face_taylor p (B:=B) vp kp Kp ep j
  obtain ⟨C,cp,cross⟩:=local_mark_crossing bp r0 r1
  refine ⟨δ,H,C,dp,hp,cp,?_⟩
  intro s hs Ω _ μ _ X xm x4 ex es m l hm hl h R sg strict P Q Y L f u z a V nh ms ls bR mR lR gap cut wx wy wm vm wi vi wp vp' cap
  have ym:=rawMark_meas X s.2.1 xm
  obtain ⟨yi,yc⟩:=squareMark_i μ X s.2.1 xm x4 ex es
  have fm:Measurable f:=by
    have mp:Measurable (@squarePart (p+1)):=by unfold squarePart unpackMat;fun_prop
    exact (measurable_const.mul ((measurable_pi_apply j).comp xm)).sub (measurable_const.mul (L.continuous.measurable.comp (mp.comp ym)))
  apply cross μ hm hl h R f fm Y ym yi yc a H δ _ wx wy hp dp ms ls bR mR lR gap wm vm wi vi wp vp'
  intro x y ev e small
  let q:=blockMark h Y x+blockMark h Y y
  have norm:=unpack_norm (p:=p+1) q
  change ‖((unpackMat q,unpackVec q,0):FaceSpace (p+1))‖^2≤e at norm
  have nle:‖((unpackMat q,unpackVec q,0):FaceSpace (p+1))‖≤δ:= (sq_le_sq₀ (norm_nonneg _) dp.le).1 (norm.trans small)
  have eq:=fitted_inputs h nh X s x y
  have t:|fittedGaussianFace j (faceBase s+(unpackMat q,unpackVec q,0))-a-L (unpackMat q,0,0)|≤H*‖((unpackMat q,unpackVec q,0):FaceSpace (p+1))‖^2:=(smooth s hs).2 _ _ nle
  change faceBase s+(unpackMat q,unpackVec q,0)=_ at eq
  rw [eq] at t
  let F:=fittedGaussianFace j (rawScatter h X x y,rawMean h X x y,s.2.2)
  change |F-a-L (unpackMat q,0,0)|≤_ at t
  have cc:=cap x y small
  have zz:z x y=u x y-L (unpackMat q,0,0):=affine_block_algebra h sg (fun v=>X v j) Y L x y
  have dd:=decision_cross (x,y) (u x y) (cut (x,y)) a (z x y) strict ev
  change |z x y-a|≤_
  have dc:cut (x,y)-u x y+(z x y-a)=(cut (x,y)-F)+(F-a-L (unpackMat q,0,0)):=by rw [zz];ring
  rw [dc] at dd
  have hh:=dd.trans ((abs_add_le ..).trans (add_le_add cc t))
  nlinarith only [hh,mul_le_mul_of_nonneg_left norm hp]

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.physical_fitted_crossing
