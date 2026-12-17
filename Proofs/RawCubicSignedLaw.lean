import NormalOrthantUndo
import RawTrialModel
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification Experiments EmpiricalCube EmpiricalFrequency ShiftedInversion Cramer EmpiricalRankEvents EmpiricalReservoir GrowingGaussian
open PolynomialBandShift (Frame features)
open ProjectedSandwich (factorLaw)

/-- Physical, unstandardized, signed first Edgeworth correction for an affine
linearization with all centered, possibly clipped cubic marks. Its two laws
use the true row covariance and true third tensor of that same affine row.
Every probability bound is uniform in the original fourth-moment price. -/
theorem raw_cubic_signed_law (p k:ℕ)[NeZero k](kp:k≤p){T B M H b ρ:ℝ}
    (tp:0≤T)(Bp:0≤B)(Mp:0≤M)(Hp:0≤H)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃G C κ K:ℝ,0<G ∧ 0<C ∧ 0<κ ∧ 0<K ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V p)(r:Ω→ℝ){q d:ℕ}(F:Frame p q d){β:ℝ}(inc:Fin k↪Fin p)(sg:V k)(L:Fin k→V (faceCount p)→L[ℝ]ℝ),
    let h:=(sqrt (n:ℝ))⁻¹
    let Y:=cubicAffine X (meanFaceCell μ X h) inc sg h L true
    3≤d→Measurable X→Measurable r→(∀j,|sg j|=1)→(∀j,‖L j‖≤H)→
    (∀x,1≤r x ∧ h*r x≤B ∧ ‖X x‖≤r x)→(∀j,∫x,X x j ∂μ=0)→
    (n:ℝ)⁻¹≤β→(∫x,r x^2 ∂μ)≤M→h^2*(∫x,r x^4 ∂μ)≤β→
    (∀t∈PolynomialBandShift.band b (G*maxFreq n p),‖∫x,liftedPhase (fun i z=>features F i (X z)) t x ∂μ‖≤ρ)→
    ∃A:Matrix (Fin k) (Fin k) ℝ,gram A=physicalGram μ Y ∧ EmpiricalGaussian.spectrum (gram A) κ K ∧
    ∀(s:Fin k→Bool)(t:V k),‖t‖≤T→
    |(transformedLaw (n:=n) μ Y).real (lowerEvent s t)-
      ((factorLaw A).real (lowerEvent s t)+h*(∑i,∑j,∑l,(∫x,Y x i*Y x j*Y x l ∂μ)*
        ddWord (factorBox A (fun j=>Iic (t j))) [i,j,l] 0)/6)|≤C*β:=by
  let J:=1+H*(2+B+M)
  let ρ₀:=(1+ρ)/2
  let b₀:=2*b
  let κ:=2*(1-ρ₀)/(b₀^2*(k:ℝ))
  let K:=(k:ℝ)*(1+J^2*M)
  let l:=(sqrt K)⁻¹;let u:=(sqrt κ)⁻¹
  let W:=1+u*J
  let G:=2*(1+b₀+u)
  have Jp:0<J:=by dsimp only [J];positivity
  have kk:0<(k:ℝ):=by exact_mod_cast NeZero.pos k
  have ρ0:0≤ρ₀:=by dsimp only [ρ₀];linarith
  have ρ1:ρ₀<1:=by dsimp only [ρ₀];linarith
  have ρgap:0<ρ₀-ρ:=by dsimp only [ρ₀];linarith
  have br:0<b₀:=by dsimp only [b₀];positivity
  have κp:0<κ:=div_pos (mul_pos (by norm_num) (sub_pos.mpr ρ1)) (mul_pos (sq_pos_of_pos br) kk)
  have Kp:0<K:=by dsimp only [K];positivity
  have lp:0<l:=inv_pos.mpr (sqrt_pos.mpr Kp)
  have up:0<u:=inv_pos.mpr (sqrt_pos.mpr κp)
  have Wp:0<W:=by dsimp only [W];positivity
  have gp:0<G:=by dsimp only [G];positivity
  have bq:0<1+J^2*M:=by positivity
  obtain ⟨D₀,vp,raw⟩:=lower_signed_edgeworth k (NeZero.pos k) ((k:ℝ)*(u*T))
    (mul_nonneg Wp.le Bp) (mul_nonneg (sq_nonneg W) Mp) (div_pos br lp) ρ0 ρ1 (mul_pos κp (sq_pos_of_pos lp)) (mul_pos Kp (sq_pos_of_pos up))
  let J₀:=(k:ℝ)*((faceCount p:ℝ)*H)
  have e1:∀ᶠ n:ℕ in atTop,2*J₀≤sqrt (n:ℝ):=by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((2*J₀)^2)] with n hn;exact le_sqrt_of_sq_le hn
  have e2:∀ᶠ n:ℕ in atTop,2*M/(ρ₀-ρ)≤(n:ℝ):=(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop _
  refine ⟨G,D₀*W^4,κ,K,gp,by positivity,κp,Kp,?_⟩
  filter_upwards [raw,e1,e2,eventually_ge_atTop 1] with n signed big₁ big₂ n1
  intro Ω _ μ _ X r q d F β inc sg L h Y hd xm rm sgu Lb hr mean bpos m2 m4 band
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have sn:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have hp:0<h:=inv_pos.mpr sn
  have h1:h≤1:=inv_le_one_of_one_le₀ (by simpa using sqrt_le_sqrt (by exact_mod_cast n1:(1:ℝ)≤n))
  have hs:h^2=(n:ℝ)⁻¹:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le]
  have nh:(n:ℝ)*h^2=1:=by rw [hs,mul_inv_cancel₀ np.ne']
  have nh4:(n:ℝ)*h^4=h^2:=by rw [show h^4=h^2*h^2 by ring,←mul_assoc,nh,one_mul]
  have sm:|h| *(k:ℝ)*((faceCount p:ℝ)*H)≤1/2:=by
    rw [abs_of_pos hp,mul_assoc];change (sqrt (n:ℝ))⁻¹*J₀≤1/2;rw [←div_eq_inv_mul,div_le_iff₀ sn];linarith only [big₁]
  have τ:=capped_row_bernoulli μ X xm r rm hp hr m2
  have cost:ρ+2*μ.real {x|1<h*‖X x‖}≤ρ₀:=by
    rw [hs,←div_eq_inv_mul] at τ
    have z:2*M≤(n:ℝ)*(ρ₀-ρ):=(div_le_iff₀ ρgap).mp big₂
    have y:2*M/(n:ℝ)≤ρ₀-ρ:=(div_le_iff₀ np).2 (by linarith only [z])
    rw [mul_div_assoc] at y;linarith only [τ,y]
  let U:=maxFreq n k
  have Upos:0≤U:=Real.rpow_nonneg np.le _
  have U1:1≤U:=Real.one_le_rpow (by exact_mod_cast n1) (by positivity)
  have Uk:U≤maxFreq n p:=by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n1:(1:ℝ)≤n);have kl:(k:ℝ)≤p:=by exact_mod_cast kp
    linarith only [kl]
  have rawgap(t:V k)(low:b₀≤‖t‖)(high:‖t‖≤G*maxFreq n p/2):‖phi μ (linLoad Y t)‖≤ρ₀:=
    (physical_cubic_gap μ F hd X xm _ inc sg h L Hp Lb sgu (by rwa [abs_of_pos hp]) sm band t low high).trans cost
  have bb:b₀≤G*maxFreq n p/2:=by
    have e:b₀≤G/2:=by dsimp only [G];linarith
    nlinarith only [e,mul_le_mul_of_nonneg_left (U1.trans Uk) gp.le]
  obtain ⟨ym,yb,yc,yi,y2⟩:=cubic_row_inputs μ X xm r rm hp h1 Bp Mp Hp hr m2 mean inc sg sgu L Lb
  have rcap(x):r x≤B/h:=(le_div_iff₀ hp).2 (by simpa [mul_comm] using (hr x).2.1)
  have yv(j):(∫x,Y x j^2 ∂μ)≤1+J^2*M:=(y2 j).trans (by dsimp only [J];linarith)
  have shell(t:V k)(s:‖t‖=b₀):‖phi μ (linLoad Y t)‖≤ρ₀:=rawgap t s.ge (s.le.trans bb)
  obtain ⟨ran,zm,zb,zc,U₀,gZ,di,spec,rel⟩:=native_shell_standardize μ Y ym yi br ρ1 bq
    (mul_nonneg Jp.le (div_nonneg Bp hp.le)) (fun x=>(yb x).trans (mul_le_mul_of_nonneg_left (rcap x) Jp.le)) yc yv shell
  let d₀:=fun j=>(sqrt (physicalGram μ Y j j))⁻¹
  let Z:=fun x=>units d₀ (Y x)
  have ran'(j):l≤d₀ j ∧ d₀ j≤u:=ran j
  have dp(j):0<d₀ j:=lp.trans_le (ran' j).1
  let A:=scaleFactor (fun j=>(d₀ j)⁻¹) U₀
  obtain ⟨fac,un⟩:=native_raw_factor μ Y d₀ dp U₀ gZ
  refine ⟨A,fac,?_,?_⟩
  · rw [show gram A=physicalGram μ Y from fac];exact shell_scatter_bounds μ Y ym yi br ρ1 yv shell
  intro s t tbound
  have weight:1≤W:=by dsimp only [W];linarith only [mul_nonneg up.le Jp.le]
  have βnonneg:0≤β:=(inv_nonneg.mpr np.le).trans bpos
  let rZ:=fun x=>W*r x
  have bbZ(x):0≤rZ x ∧ h*rZ x≤W*B:=⟨mul_nonneg Wp.le (zero_le_one.trans (hr x).1),
    by change h*(W*r x)≤W*B;nlinarith only [mul_le_mul_of_nonneg_left (hr x).2.1 Wp.le]⟩
  have zr(x):‖Z x‖≤rZ x:=(zb x).trans ((mul_le_mul_of_nonneg_left (yb x) up.le).trans (by dsimp only [rZ,W,J];nlinarith only [zero_le_one.trans (hr x).1]))
  have price(j:ℕ): (n:ℝ)*(∫x,(h*rZ x)^j ∂μ)=W^j*((n:ℝ)*h^j)*(∫x,r x^j ∂μ):=by
    simp_rw [show ∀x,h*rZ x=(W*h)*r x by intro x;dsimp only [rZ];ring,mul_pow,integral_const_mul];ring
  have uhi:u*U≤G*maxFreq n p/2:=by
    have e:u≤G/2:=by dsimp only [G];linarith
    nlinarith only [mul_le_mul_of_nonneg_right e Upos,mul_le_mul_of_nonneg_left Uk gp.le]
  have test(v:V k)(lo:b₀/l≤‖v‖)(hi:‖v‖≤U):‖phi μ (linLoad Z v)‖≤ρ₀:=by
    exact rel rawgap v lo ((le_div_iff₀ up).2 (by simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hi up.le).trans uhi))
  have corner:(∑j,units d₀ t j)≤(k:ℝ)*(u*T):=by
    have one(j):units d₀ t j≤u*T:=(le_abs_self _).trans ((norm_le_pi_norm _ _).trans ((coordinate_units_bounds t d₀ lp.le ran' up.le).2.trans (mul_le_mul_of_nonneg_left tbound up.le)))
    exact (sum_le_sum (s:=Finset.univ) (fun j _=>one j)).trans_eq (by simp)
  have ans:=signed μ Z zm rZ U₀ (β:=W^4*β) (rm.const_mul W)
    (bpos.trans (le_mul_of_one_le_left βnonneg (one_le_pow₀ weight))) bbZ zr
    (by rw [price,nh,mul_one];exact mul_le_mul_of_nonneg_left m2 (sq_nonneg W))
    (by rw [price,nh4,mul_assoc];exact mul_le_mul_of_nonneg_left m4 (pow_nonneg Wp.le _)) zc
    (fun i j=>(congrFun (congrFun gZ i) j).symm) di spec test s (units d₀ t) corner
  dsimp only [Z] at ans
  rw [←un,undo_lower_sample μ Y ym d₀ dp,undo_lower_gaussian A d₀ dp,undo_lower_words μ Y A d₀ dp t] at ans
  simpa only [mul_assoc] using ans
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.raw_cubic_signed_law
