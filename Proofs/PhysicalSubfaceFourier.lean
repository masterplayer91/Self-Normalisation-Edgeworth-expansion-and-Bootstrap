import PhysicalSignedRowInputs
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Specification Experiments CubeDensityChart ShiftedInversion EmpiricalFrequency
open PolynomialBandShift (Frame features)
open ProjectedSandwich (factorLaw event)

/-- All Fourier, covariance projection, radial moment, and frequency premises
are connected to the actual original rows and the derivative of a fitted
quadratic scatter. The reference is the signed projection of the original
Gaussian law even when the tested coordinate set is proper. -/
theorem physical_subface_fourier (p k:ℕ){H B M U b ρ κ K:ℝ}
    (hp:0≤H)(Bp:0≤B)(mp:0≤M)(up:0≤U)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V p)(xm:Measurable X)(r:Ω→ℝ)(rm:Measurable r)(A:Matrix (Fin p) (Fin p) ℝ)
    (ι:Fin k↪Fin p)(e:V k)(L:Fin k→FaceSpace p→L[ℝ]ℝ){q:ℕ}(F:Frame p q 2){β:ℝ},
    let S:Entries p:=A*A.transpose;let h:=(sqrt (n:ℝ))⁻¹
    let bandTop:=(n:ℝ)^(11+5*(k:ℝ))
    let row:=fun (sg:ℝ) x j=>sg*e j*X x (ι j)-h*L j (marker X S x)
    (∀j,|e j|=1)→(∀j,‖L j‖≤H)→‖S‖≤U→
    (∀i,MemLp (fun x=>X x i) 4 μ)→(∀i,∫x,X x i ∂μ=0)→(∀i j,∫x,X x i*X x j ∂μ=S i j)→
    (∀j,S j j=1)→(∀z:V p,κ*rowEnergy z≤GaussianOrthant.bil S z z ∧ GaussianOrthant.bil S z z≤K*rowEnergy z)→
    (∀x,1≤r x ∧ h*r x≤B ∧ ‖X x‖≤r x)→(n:ℝ)⁻¹≤β→
    (n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M→(n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β→
    (∀t∈PolynomialBandShift.band b (2*bandTop),‖∫x,liftedPhase (fun i z=>features F i (X z)) t x ∂μ‖≤ρ)→
    ∀(s:Fin k→Bool)(t:V k),0≤∑j,t j→
    |((transformedLaw (n:=n) μ (row 1)).real (event s t)+(transformedLaw (n:=n) μ (row (-1))).real (event s t))/2-
      ((factorLaw A).map (fun x j=>e j*x (ι j))).real (event s t)|≤C*β:=by
  let J:=1+H*(1+U)
  have jp:1≤J:=by dsimp [J];nlinarith only [mul_nonneg hp (show 0≤1+U by linarith)]
  obtain ⟨C,cp,est⟩:=paired_primitive_orthants k jp Bp mp (b:=2*b) (by positivity) r0 r1 (K:=K) κp
  let G:=(k:ℝ)*((p:ℝ)^2*H)
  have large:∀ᶠ n:ℕ in atTop,2*G≤sqrt (n:ℝ):=by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((2*G)^2)] with n hn;exact le_sqrt_of_sq_le hn
  refine ⟨C,cp,?_⟩
  filter_upwards [est,large,eventually_ge_atTop 1] with n gen big hn
  intro Ω _ μ _ X xm r rm A ι e L q F β S h bandTop row s1 lb sb x4 ex es diag spec supp bb m2 m4 band s t ts
  obtain ⟨D,gram,dg,ss,gl⟩:=certified_subface A ι e s1 diag spec
  let X₀:Ω→V k:=fun x j=>e j*X x (ι j)
  let Y₀:Ω→V k:=fun x j=> -(L j (marker X S x))
  have mx:Measurable X₀:=by unfold X₀;fun_prop
  have my:Measurable Y₀:=measurable_pi_lambda _ (fun j=>((L j).continuous.measurable.comp (marker_meas X xm S)).neg)
  have xc(j:Fin k):∫x,X₀ x j ∂μ=0:=by dsimp [X₀];rw [integral_const_mul,ex,mul_zero]
  have xi(j:Fin k):Integrable (fun x=>X₀ x j) μ:=((x4 (ι j)).integrable (by norm_num)).const_mul _
  have yi(j:Fin k):Integrable (fun x=>Y₀ x j) μ:=(marker_mean μ X xm S x4 ex es (L j)).1.neg
  have yc(j:Fin k):∫x,Y₀ x j ∂μ=0:=by dsimp [Y₀];rw [integral_neg,(marker_mean μ X xm S x4 ex es (L j)).2,neg_zero]
  have lp(j:Fin k):MemLp (fun x=>X₀ x j) 2 μ:=((x4 (ι j)).mono_exponent (by norm_num : (2:ENNReal)≤4)).const_mul _
  have ci(i j:Fin k):Integrable (fun x=>X₀ x i*X₀ x j) μ:=(lp i).integrable_mul (lp j)
  have cov(i j:Fin k):(∫x,X₀ x i*X₀ x j ∂μ)=(D*D.transpose) i j:=by
    have eq(x):X₀ x i*X₀ x j=(e i*e j)*(X x (ι i)*X x (ι j)):=by dsimp [X₀];ring
    simp_rw [eq];rw [integral_const_mul,es,gram]
  have xl(x):‖X₀ x‖≤r x:=by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans (supp x).1)).2;intro j
    rw [show X₀ x j=e j*X x (ι j) by rfl,norm_mul,Real.norm_eq_abs (e j),s1,one_mul];exact (norm_le_pi_norm _ _).trans (supp x).2.2
  have yl(x):‖Y₀ x‖≤J*(r x)^2:=by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans jp) (sq_nonneg _))).2;intro j
    change ‖-(L j (marker X S x))‖≤_;rw [norm_neg]
    have a:=(L j).le_opNorm (marker X S x)
    have d:=mul_le_mul (lb j) (marker_bound X S r x (supp x).1 (supp x).2.2 up sb) (norm_nonneg _) hp
    apply a.trans (d.trans _);dsimp [J];nlinarith only [sq_nonneg (r x)]
  have pos:0<sqrt (n:ℝ):=sqrt_pos.mpr (by exact_mod_cast hn)
  have small:|h| *(k:ℝ)*((p:ℝ)^2*H)≤1/2:=by
    dsimp [h];rw [abs_of_pos (inv_pos.mpr pos)]
    change _≤_
    calc (sqrt (n:ℝ))⁻¹*↑k*((p:ℝ)^2*H)=G/(sqrt (n:ℝ)):=by dsimp [G];ring
         _≤1/2:=(div_le_iff₀ pos).2 (by linarith)
  have eq(sg:ℝ):physicalRow X₀ Y₀ sg h=row sg:=by
    funext x j;dsimp [physicalRow,X₀,Y₀,row];ring
  have gp(sg:ℝ)(su:|sg|=1)(z:V k)(lo:2*b≤‖z‖)(hi:‖z‖≤bandTop):
      ‖Cramer.phi μ (linLoad (physicalRow X₀ Y₀ sg h) z)‖≤ρ:=by
    rw [eq];apply actual_quadratic_row_gap μ F (by decide) X S ι (fun j=>sg*e j) L hp lb (fun j=>by rw [abs_mul,su,s1,one_mul]) small band z lo
    simpa using hi
  have result:=gen μ X₀ Y₀ r D mx my rm bb (fun x=>⟨zero_le_one.trans (supp x).1,(supp x).2.1⟩) xl yl m2 m4 xi yi xc yc ci cov dg ss gp s t ts
  change |((transformedLaw (n:=n) μ (physicalRow X₀ Y₀ 1 h)).real _+
    (transformedLaw (n:=n) μ (physicalRow X₀ Y₀ (-1) h)).real _)/2-(factorLaw D).real _|≤_ at result
  rw [eq,eq,←gl] at result;exact result

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.physical_subface_fourier
