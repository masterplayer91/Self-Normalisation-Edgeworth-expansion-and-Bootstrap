import JointRankCoverage
import OneSidedProgram
import CorrectedFoldIdentity
import CubeObservedPrice
open MeasureTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalCube EmpiricalReservoir OrdinaryCLT SampleMarks EmpiricalMoments

theorem full_state_rows {Ω:Type*}[MeasurableSpace Ω]{n p:ℕ}[NeZero n](X:Ω→Vec p)(h a:ℝ)(z:Fin n→Ω)
    (hs:h^2*(n:ℝ)=1):fullFaceState h X a z=rawFaceRows (fun i=>X (z i)) a h:=by
  let g:=glue (X:=Ω) n 0
  obtain ⟨⟨x,y⟩,rfl⟩:=g.surjective z
  rw [state_glue,fold_face_exact X x y a h (by simpa using hs)];rfl

theorem physical_scale_range {p n:ℕ}[NeZero n](x:Rows n p)(j:Fin p)(wf:wellScaled x):
    let h:=(sqrt (n:ℝ))⁻¹
    h*columnNorm x j=sqrt (m2 x j j) ∧ 0<columnNorm x j ∧ sqrt (m2 x j j)≤3:=by
  intro h
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have rp:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have hp:0<h:=inv_pos.mpr rp
  have hs:h^2=(n:ℝ)⁻¹:=by dsimp [h];rw [inv_pow,sq_sqrt np.le]
  have cov:(rawSecond h x j j)=m2 x j j:=by dsimp only [rawSecond,m2,ave];rw [hs,div_eq_inv_mul]
  have c:h*columnNorm x j=sqrt (m2 x j j):=(rawSecond_norm x hp j).trans (congrArg sqrt cov)
  have vpos:0 < inSample x j j:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1/4) (wf.2.1 j)
  have sqpos:0<sqrt (inSample x j j):=sqrt_pos.mpr vpos
  have vs:=wf.2.2 j
  change 1/2≤(sqrt (inSample x j j))⁻¹ at vs
  rw [inv_eq_one_div,le_div_iff₀ sqpos] at vs
  have vmax:inSample x j j≤4:=by
    have q:sqrt (inSample x j j)≤2:=by linarith only [vs]
    have w:=pow_le_pow_left₀ sqpos.le q 2;rw [sq_sqrt vpos.le] at w;norm_num at w;exact w
  have mr:OrdinaryCLT.rawMean h x j=fittedMean x j:=by dsimp only [OrdinaryCLT.rawMean,fittedMean];simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,hs]
  have mb:|OrdinaryCLT.rawMean h x j|≤1:=by rw [mr];exact (abs_coord ..).trans wf.1
  have e:=inSample_raw h (by rw [hs,mul_inv_cancel₀ np.ne']) x j j
  rw [cov] at e
  have mpos:0<m2 x j j:=by nlinarith only [e,vpos,sq_nonneg (OrdinaryCLT.rawMean h x j)]
  have bound:m2 x j j≤9:=by nlinarith only [e,vmax,pow_le_pow_left₀ (abs_nonneg _) mb 2,sq_abs (OrdinaryCLT.rawMean h x j)]
  have hc:0<h*columnNorm x j:=c.symm ▸ sqrt_pos.mpr mpos
  exact ⟨c,pos_of_mul_pos_right hc hp.le,(sqrt_le_iff).mpr ⟨by norm_num,by nlinarith only [bound]⟩⟩

theorem numerator_row_price {Ω:Type*}[MeasurableSpace Ω]{p n:ℕ}[NeZero n](X:Ω→Vec p)(z:Fin n→Ω):
    let h:=(sqrt (n:ℝ))⁻¹;let r:=fun v=>1+‖X v‖;let data:=fun i=>X (z i)
    parentPrice p n (rowFourth data)≤(1+256*(p:ℝ))*fourthWidth h r z:=by
  intro h r data
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hs:h^2=(n:ℝ)⁻¹:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le]
  have h4:h^4=(n:ℝ)⁻¹*(n:ℝ)⁻¹:=by rw [show h^4=h^2*h^2 by ring,hs]
  have q:(∑i,‖data i‖^4)≤∑i,r (z i)^4:=sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (by dsimp [data,r];linarith) 4)
  have b:0≤∑i,r (z i)^4:=sum_nonneg (fun i _=>by positivity)
  unfold parentPrice rowFourth fourthWidth
  simp_rw [mul_pow];rw [←Finset.mul_sum,hs,h4,div_eq_mul_inv]
  nlinarith only [mul_le_mul_of_nonneg_left q (show 0≤(p:ℝ)*(n:ℝ)⁻¹*(n:ℝ)⁻¹ by positivity),
    mul_nonneg (Nat.cast_nonneg p) (inv_nonneg.mpr np.le),mul_nonneg (mul_nonneg (inv_nonneg.mpr np.le) (inv_nonneg.mpr np.le)) b]

theorem fitted_cutoff_face_width {Ω:Type*}[MeasurableSpace Ω]{p n:ℕ}[NeZero n](flag:Bool)(X:Ω→Vec p)(a:ℝ)(z:Fin n→Ω)
    (t:ℝ){J:ℝ}(jp:0≤J):
    let data:=fun i=>X (z i);let h:=(sqrt (n:ℝ))⁻¹;let r:=fun y=>1+‖X y‖
    wellScaled data→|t-fittedCenter (n:=n) flag (cubeParent data) a|≤J*parentPrice p n (rowFourth data)→∀j,
    |effectiveNumeratorCut h data t j-correctedFace flag j (fullFaceState h X a z)|≤
       (3*J*(1+256*(p:ℝ)))*fourthWidth h r z:=by
  intro data h r wf width j
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hs:h^2*(n:ℝ)=1:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le,inv_mul_cancel₀ np.ne']
  have sc:=physical_scale_range data j wf
  have vpos(i):0 < inSample data i i:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1/4) (wf.2.1 i)
  have face:=corrected_data_face data a h vpos flag j
  change correctedFace flag j (rawFaceRows data a h)=sqrt (m2 data j j)*fittedCenter (n:=n) flag (cubeParent data) a at face
  rw [effectiveNumeratorCut,if_neg sc.2.1.ne',sc.1,full_state_rows X h a z hs,face,←mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_mul sc.2.2 width (abs_nonneg _) (by norm_num)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (numerator_row_price X z) jp) (by norm_num:0≤(3:ℝ))).trans_eq (by ring))
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.fitted_cutoff_face_width
