import FiniteOmissionParity
open MeasureTheory Real Set Finset Matrix
open scoped BigOperators Classical Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian

/-- Parameterize all genuinely retained rows together. The fixed entry z is
the empirical inverse sample size, and m*z is their omitted Gaussian variance. -/
def manyAxes {p m:ℕ}(z:ℝ)(R:Entries p)(v:Fin m→RawRow p)(u:Fin m→ℝ):Axes p:=
  (z,(1-m*z) • R+∑l,u l^2 • (v l).2.1,
    ∑l,u l^3 • (v l).2.2.1,∑l,u l^4 • (v l).2.2.2)

def manyMean {p m:ℕ}(s:Axes p)(v:Fin m→RawRow p)(u:Fin m→ℝ):Vec p:=
  fun i=>(∑l,u l*(v l).1 i)/sqrt (s.2.1 i i)

def manyPrecision {p m:ℕ}(z:ℝ)(H:Entries p)(s:Axes p):Entries p:=
  fun i j=>sqrt (s.2.1 i i)*H i j*sqrt (s.2.1 j j)/(1-m*z)

def retainedOrdinate {p m:ℕ}(z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)
    (a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(v:Fin m→RawRow p)(u:Fin m→ℝ):ℝ:=
  let s:=manyAxes z R v u
  ∫y in fittedRegion (physicalFit q a k0 k g) C s,gaussianKernel (manyPrecision (m:=m) z H s) (manyMean s v u) y

theorem reflected_retained {p m:ℕ}(z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)
    (a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(v:Fin m→RawRow p)(u:Fin m→ℝ):
    retainedOrdinate z R H q a C k0 k g v (-u)=retainedOrdinate z R H q a C k0 k g v u:=by
  let S:=manyAxes z R v u
  let F:=physicalFit q a k0 k g
  have ss:manyAxes z R v (-u)=reflectedAxes S:=by
    simp only [manyAxes,S,reflectedAxes,Pi.neg_apply,even_two.neg_pow,
       show ∀x:ℝ,(-x)^3= -(x^3) by intro x;ring,
       show ∀x:ℝ,(-x)^4=x^4 by intro x;ring,neg_smul,sum_neg_distrib]
  have me:manyMean (reflectedAxes S) v (-u)= -manyMean S v u:=by
    funext i;simp only [manyMean,reflectedAxes,Pi.neg_apply,neg_mul,sum_neg_distrib,neg_div]
  have ds:(fun y:Vec p=> -y)⁻¹' fittedRegion F C (reflectedAxes S)=fittedRegion F C S:=by
    ext y;change ‖-y‖≤min C (physicalFit q a k0 k g (reflectedAxes S,-y)) ↔ _
    rw [norm_neg,even_physical_fit];rfl
  have tr:=(Measure.measurePreserving_neg (volume:Measure (Vec p))).setIntegral_preimage_emb
    ((MeasurableEquiv.neg (Vec p)).measurableEmbedding)
    (gaussianKernel (manyPrecision (m:=m) z H S) (-manyMean S v u)) (fittedRegion F C (reflectedAxes S))
  rw [ds] at tr
  have e(y:Vec p):gaussianKernel (manyPrecision (m:=m) z H S) (-manyMean S v u) (-y)=
      gaussianKernel (manyPrecision (m:=m) z H S) (manyMean S v u) y:=by
    unfold gaussianKernel
    rw [show -y- -manyMean S v u= -(y-manyMean S v u) by abel,neg_shape]
  simp_rw [e] at tr
  unfold retainedOrdinate;dsimp only;rw [ss,me];exact tr.symm

private theorem signed_jet (d r:ℕ)(f g:ℝ→ℝ)(rf:∀t,f t=(-1:ℝ)^d*g (-t)):
    iteratedDeriv r f 0=(-1:ℝ)^(d+r)*iteratedDeriv r g 0:=by
  rw [pow_add,funext rf]
  rcases Nat.even_or_odd d with hd|hd
  · simpa only [hd.neg_one_pow,one_mul,smul_eq_mul,neg_zero] using iteratedDeriv_comp_neg r g 0
  · simp only [hd.neg_one_pow,neg_one_mul,iteratedDeriv_neg,iteratedDeriv_comp_neg,neg_zero,smul_eq_mul];ring

/-- The numerator of a mixed Taylor coefficient. Scaling by factorials is
irrelevant for the vanishing assertion. -/
def thirdMixedJet (i j k:ℕ)(f:ℝ→ℝ→ℝ→ℝ):ℝ:=
  iteratedDeriv i (fun x=>iteratedDeriv j (fun y=>iteratedDeriv k (fun z=>f x y z) 0) 0) 0

theorem third_odd_jet (i j k:ℕ)(f:ℝ→ℝ→ℝ→ℝ)(even:∀x y z,f x y z=f (-x) (-y) (-z))
    (odd:Odd (i+j+k)): thirdMixedJet i j k f=0:=by
  let Z:=fun x y=>iteratedDeriv k (fun z=>f x y z) 0
  have rz (x y):Z x y=(-1:ℝ)^k*Z (-x) (-y):=by
    simpa [Z] using signed_jet 0 k (f x y) (f (-x) (-y)) (by simpa only [pow_zero,one_mul] using even x y)
  let Y:=fun x=>iteratedDeriv j (fun y=>Z x y) 0
  have ry (x):Y x=(-1:ℝ)^(k+j)*Y (-x):=signed_jet k j (Z x) (Z (-x)) (rz x)
  have h:=signed_jet (k+j) i Y Y ry
  rw [show k+j+i=i+j+k by omega,odd.neg_one_pow,neg_one_mul] at h
  change iteratedDeriv i Y 0=0;linarith

/-- In particular, the sole order n⁻³ᐟ² term with three defects (3,3,3)
has coefficient exactly zero on every signed branch, before integration,
for all finite omission variances and arbitrary joint skewness. -/
theorem third_defect_parity {p:ℕ}(z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)
    (a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(v:Fin 3→RawRow p)
    (i j l:ℕ)(odd:Odd (i+j+l)):
    thirdMixedJet i j l (fun s t w=>retainedOrdinate z R H q a C k0 k g v ![s,t,w])=0:=by
  apply third_odd_jet _ _ _ _ _ odd
  intro s t w
  have e: -(![s,t,w]:Fin 3→ℝ) = ![-s,-t,-w]:=by ext i;fin_cases i <;>rfl
  rw [←e];exact (reflected_retained ..).symm
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.third_defect_parity
