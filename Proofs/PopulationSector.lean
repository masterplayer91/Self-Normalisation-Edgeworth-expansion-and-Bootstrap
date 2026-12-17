import SelectedMass
import ModelDesmoothing
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators
namespace SelfNormalized.CutProjection
open SelfNormalized.Specification SelfNormalized.ProjectionDisk SelfNormalized.Experiments
open SelfNormalized.EndpointVariance SelfNormalized.RowCoefficient SelfNormalized.GaussianSymbols
open SelfNormalized.OperatorCylinder SelfNormalized.ProjectedSandwich SelfNormalized.ShiftedInversion
open SelfNormalized.PopulationAssembly SelfNormalized.CapFourier SelfNormalized.WildFourier
open SelfNormalized.CoarseSample SelfNormalized.GrowingGaussian SelfNormalized.RareGaussian SelfNormalized.Occupancy

private theorem endpointGeometry {M:ℝ} (m0:0≤M) {p:ℕ} (hp:0<p) {d:ℝ} (d1:1≤d) :
    sampleHeight M p d≤sqrt (2/endpointDecay M)*sqrt (ell p)*sqrt d := by
  have l1:1≤ell p:=by dsimp [ell];linarith [Real.log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  have e0:=endpointDecay_pos m0
  have d0:0≤d:=by linarith
  have l0:0≤ell p:=by linarith
  have z:=mul_le_mul_of_nonneg_right l1 d0
  have u:=mul_le_mul_of_nonneg_left d1 l0
  unfold sampleHeight
  apply (sqrt_le_sqrt (show (ell p+d)/endpointDecay M≤(2/endpointDecay M)*ell p*d by
    apply (div_le_iff₀ e0).mpr
    have eq:(2/endpointDecay M)*ell p*d*endpointDecay M=2*ell p*d:=by field_simp
    rw [eq];nlinarith only [z,u])).trans_eq
  rw [sqrt_mul (mul_nonneg (by positivity) l0),sqrt_mul (by positivity :0≤2/endpointDecay M)]

private theorem cap_spectral_constants {κ b ρ:ℝ} (kp:0<κ) (bp:0<b) (r0:0≤ρ) (r1:ρ<1) :
    ∃r c:ℝ,ρ<r ∧ r<1 ∧ 0<c ∧ 2*c≤(1-r^2)/8 ∧ 2*c*b^2≤(1-r^2)/8 ∧ 4*c≤κ :=by
  let r:=(1+ρ)/2
  have h:r<1:=by dsimp [r];linarith
  have m:ρ<r:=by dsimp [r];linarith
  have sq:0<1-r^2:=by nlinarith [mul_pos (sub_pos.mpr h) (show 0<1+r by linarith)]
  let c:=min (κ/4) (min ((1-r^2)/16) ((1-r^2)/(16*b^2)))
  have c0:0<c:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have a:=min_le_left (κ/4) (min ((1-r^2)/16) ((1-r^2)/(16*b^2)))
  have b1:= (min_le_right (κ/4) (min ((1-r^2)/16) ((1-r^2)/(16*b^2)))).trans (min_le_left _ _)
  have b2: c≤(1-r^2)/(16*b^2):=(min_le_right ..).trans (min_le_right ..)
  have g: c*(16*b^2)≤1-r^2:=(le_div_iff₀ (by positivity)).mp b2
  refine ⟨r,c,m,h,c0,?_,?_,?_⟩ <;> change _ at a b1 <;> first | dsimp only [c];linarith only [a,b1] | nlinarith only [g]

/-- An arbitrary prescribed exponential relative accuracy on each physical
oriented event. The dimension base is selected before precision, sieve size
and physical polynomial degree. The same fixed, nonnegative cap is used for
every coordinate and all rectangles. -/
theorem sampling_sector {κ K b ρ:ℝ} (kpos:0<κ) (Kpos:0<K) (bpos:0<b) (r0:0≤ρ) (r1:ρ<1) :
    ∃Z:ℝ,1≤Z ∧ ∀{q M:ℝ}(s:ℕ),3≤q→0≤M→2≤s→∀precision:ℝ,0<precision→
    ∃L:ℝ,0<L ∧ ∀C:ℝ,0<C→∀ᶠ d:ℝ in atTop,∀ {p k n dim:ℕ} (P:RowLaw p) (A:Mat p)
    (I:Finset (Fin p)) (e:Fin k↪Fin p) (sg t:Vec k) (strict:Fin k→Bool),
    0<n→0<p→0<k→(∀i,e i∈I)→(∀i,sg i*sg i=1)→I.Nonempty→I.card≤dim→
    (I.card:ℝ)≤C*d→(k:ℝ)≤C*d→tailScale n p q≤exp (1-d)→
    ((wScale n p)^s≤exp (1-d) ∨ (q≤4 ∧ ∀i j l,(∫x:Vec p,x i*x j*x l ∂(P:Measure _))=0))→
    standardRows P→momentBound P q M→spectralBounds P κ K→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P dim b ρ→
    (∀i,|t i|≤sampleHeight M p d)→
    let τ:=(d*paperX n p)⁻¹
    let u:=(ell p*d^(5/4:ℝ))⁻¹
    let B:=selectOriented e sg ⁻¹' (event strict t)
    |(rowArray n P).real {x | modifiedStatistic τ (physCap fixedCap u) x∈B} -
      testedQm P τ n (physicalCap L d) A B| ≤ Z^k*exp (-precision*d)*gaussianBoundary A B 0 :=by
  obtain ⟨r,c,gap,rp,cp,ca,cb,dc⟩:=cap_spectral_constants kpos bpos r0 r1
  obtain ⟨Z,z1,cost⟩:=population_projected_cost kpos Kpos cp
  refine ⟨Z,z1,?_⟩
  intro q M s hq m0 hs pp pp0
  let E:=pp+4
  let L:=8*(2*E+3)
  have ep:0≤E:=by dsimp [E];linarith
  have lp:0<L:=by dsimp [L];linarith
  refine ⟨L,lp,?_⟩
  intro C C0
  let Cx:=max 1 (max C (sqrt (2/endpointDecay M)))
  have cx1:1≤Cx:=le_max_left ..
  have cc:C≤Cx:=(le_max_left ..).trans (le_max_right ..)
  have ec:sqrt (2/endpointDecay M)≤Cx:=(le_max_right ..).trans (le_max_right ..)
  let v:=tubeConstant Cx κ
  let T:=8*exp ((v*v*(1+v)+v)*v)
  have v0:0≤v:=by dsimp [v,tubeConstant];linarith [sq_nonneg (1+κ⁻¹)]
  have T1:1≤T:=by
    have ex:=one_le_exp_iff.mpr (show 0≤(v*v*(1+v)+v)*v by positivity)
    dsimp only [T];linarith
  obtain ⟨Kχ,kχ0,d1,d2,d3,sz,off⟩:=fixedCap_bounds
  have mχ:=fixedCap_smooth.continuous.measurable
  have chib:=fun y=>(fixedCap_range y).2
  filter_upwards [retained_projection hq m0 cx1 ep (show 8*(2*E+3)≤L from le_rfl) kpos Kpos kχ0 bpos r0 rp
      gap cp ca cb dc s hs fixedCap _ _ d1 d2 d3 sz off fixedCap_local chib,
    cost s (by omega :1≤s) (by linarith :2<q) m0 cx1 T1 pp0 lp,
    retained_disk_radii lp cx1,eventually_ge_atTop (1:ℝ)] with d law paid rr d1'
  intro p k n dim P A I e sg t strict hn hp hk mem signs ni idim ic kc tail mode std mom spec af cg ht τ u B
  let sym:Bool:=decide (¬(wScale n p)^s≤exp (1-d))
  have ss: sym=true → q≤4 ∧ ∀i j l,(∫x:Vec p,x i*x j*x l ∂(P:Measure _))=0 :=by
    intro h;apply mode.resolve_left;simpa only [sym,decide_eq_true_eq] using h
  have cu:sym=false →(wScale n p)^s≤exp (1-d):=by simp [sym]
  obtain ⟨F,hF,ff⟩:=existsLowerFactor P A e sg af
  let R:Mat k:=correl (lowerLaw P e sg)
  have fac:F*F.transpose=R:=by ext i j;exact hF i j
  have rs(i j:Fin k): R i j=R j i:=by simp [R,correl,mul_comm]
  have low (w:Vec k):κ*var w≤GaussianOrthant.bil R w w:=by simpa only [R,var,GaussianOrthant.bil,mul_assoc] using (spectralLower P e sg signs spec w).1
  have high (w:Vec k):GaussianOrthant.bil R w w≤K*var w:=by simpa only [R,var,GaussianOrthant.bil,mul_assoc] using (spectralLower P e sg signs spec w).2
  obtain ⟨wh,_⟩:=whiten_covariance F R fac rs kpos Kpos low high
  obtain ⟨vi,_,lo,_⟩:=GaussianOrthant.covariance_precision_bounds R rs kpos Kpos low high
  let N:=loadingN e sg (sqrt n)⁻¹
  have nn:0<(n:ℝ):=Nat.cast_pos.mpr hn
  have gram: loadedCovariance P I N n=R:=by
    rw [show N=selectedLoad e (fun j=>(sqrt n)⁻¹*sg j) from load_selected_N e sg _,
      selectedCov P e sg I mem]
    ext i j;simp [iidCov,inv_pow,nn.ne',R]
  let σ:=exp (-(c*n/(8*(k:ℝ))))
  let w:=exp (-(c*n/(16*(k:ℝ))))
  have w1:w≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have sig1:σ≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have d0:0≤d:=by linarith
  have big:=mul_le_mul_of_nonneg_right cc d0
  have kd:=kc.trans big
  have h0:0≤sampleHeight M p d:=sqrt_nonneg _
  have hb: sampleHeight M p d≤Cx*sqrt (ell p)*sqrt d :=(endpointGeometry m0 hp d1').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ec (sqrt_nonneg _)) (sqrt_nonneg _))
  have el:1≤ell p:=by dsimp [ell];linarith [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  obtain ⟨_,_,u0,u4,_⟩:=rr k (ell p) el kd
  obtain ⟨dn,estimate⟩:=paid hn hp hk kd tail (mode.imp_right And.left)
  have diag (i:Fin k):R i i=1:=(standardLower P e sg signs std i).2
  have full:=law P I e sg t F (white F R) R⁻¹ sym strict (sampleHeight M p d) w σ K⁻¹ hn hp hk
    e.injective mem signs ni idim mom std cg ss tail cu (ic.trans big) kd h0 hb ht
    (fac.trans gram.symm) (Matrix.mul_eq_one_comm.mp wh) wh (fun i=>gram ▸ diag i) (fun i j=>gram ▸ rs i j)
    (fun x=>gram ▸ low x) (fun x=>gram ▸ high x) (by rw [fac];exact vi) (inv_pos.mpr Kpos) lo (exp_pos _) w1
    (exp_pos _) sig1 dn
  have im:=selected_error_transfer P std hn I e mem sg t signs strict τ u u0 (by linarith only [u4]) fixedCap mχ
    chib (fun y h=>(off y h).1) A F R⁻¹ ff (by rw [fac];exact vi) (inv_pos.mpr Kpos) lo full
  exact im.trans (mul_le_mul_of_nonneg_right estimate ENNReal.toReal_nonneg)
end SelfNormalized.CutProjection
end
end
