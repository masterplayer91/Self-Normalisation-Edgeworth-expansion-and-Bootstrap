import ActualOrthantTransforms
import PairedCentralBand
open MeasureTheory Real Complex Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion ProjectionDisk

def physicalRow {k Ω}(X D:Ω→V k)(sg h:ℝ)(x:Ω):V k:=
  sg • X x+h • D x

def src {k Ω}(X:Ω→V k)(h:ℝ)(ξ:V k)(x:Ω):ℂ:=(h:ℂ)*contourLoad X 1 ξ x

def rowEnergy {k}(ξ:V k):ℝ:=∑j,(ξ j)^2

theorem energy_nonneg {k}(ξ:V k):0≤rowEnergy ξ:=sum_nonneg (fun j _=>sq_nonneg _)

theorem source_bound {k Ω}(X:Ω→V k)(h:ℝ)(ξ:V k)(x:Ω):
    ‖src X h ξ x‖≤(k:ℝ)*(1+sqrt (rowEnergy ξ))*(|h| *‖X x‖):=by
  have hz(j):‖contour 1 ξ j‖≤1+sqrt (rowEnergy ξ):=by
    have u:|ξ j|≤sqrt (rowEnergy ξ):=le_sqrt_of_sq_le (by rw [sq_abs];exact single_le_sum (fun l _=>sq_nonneg (ξ l)) (mem_univ j))
    change ‖((1:ℝ):ℂ)+(ξ j:ℂ)*Complex.I‖≤_
    exact (norm_add_le ..).trans (by simp [norm_mul,Real.norm_eq_abs,u])
  unfold src;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs];unfold contourLoad
  have s:=norm_sum_le Finset.univ (fun j=>contour 1 ξ j*(X x j:ℂ))
  have pt(j):‖contour 1 ξ j*(X x j:ℂ)‖≤(1+sqrt (rowEnergy ξ))*‖X x‖:=by
    rw [norm_mul,Complex.norm_real];exact mul_le_mul (hz j) (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)
  have s':=s.trans ((sum_le_sum (fun j _=>pt j)).trans_eq (by simp : (∑_j:Fin k,(1+sqrt (rowEnergy ξ))*‖X x‖)=(k:ℝ)*((1+sqrt (rowEnergy ξ))*‖X x‖)))
  exact (mul_le_mul_of_nonneg_left s' (abs_nonneg h)).trans_eq (by ring)

theorem source_real {k Ω}(X:Ω→V k)(h:ℝ)(ξ:V k)(x:Ω):
    (src X h ξ x).re=h*linLoad X 1 x:=by
  unfold src contourLoad contour linLoad
  simp [Complex.mul_re,Complex.re_sum]

theorem source_center {k Ω}[MeasurableSpace Ω](μ:Measure Ω)(X:Ω→V k)
    (ix:∀j,Integrable (fun x=>X x j) μ)(xc:∀j,∫x,X x j ∂μ=0)(h:ℝ)(ξ:V k):
    ∫x,src X h ξ x ∂μ=0:=by
  unfold src contourLoad;rw [integral_const_mul,integral_finset_sum]
  · simp [integral_const_mul,integral_complex_ofReal,xc]
  · intro j _;exact ((ix j).ofReal).const_mul _

theorem source_scale {k Ω}(X D:Ω→V k)(sg h:ℝ)(ξ:V k)(x:Ω):
    (h:ℂ)*contourLoad (physicalRow X D sg h) 1 ξ x=(sg:ℂ)*src X h ξ x+src D (h^2) ξ x:=by
  unfold src physicalRow contourLoad
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ofReal_add,ofReal_mul,ofReal_pow,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

/-- The transformed vector is an actual row X with a centered quadratic
perturbation hD. The error is computed solely from the displayed second and
fourth radial moments, including at an empirical parent. -/
theorem actual_rows_central {k Ω}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (X D:Ω→V k)(xm:Measurable X)(dm:Measurable D)(n:ℕ)(hn:0<n)
    (r:Ω→ℝ)(rm:Measurable r){h B J M β:ℝ}(hp:0≤h)(bp:0≤B)(jp:1≤J)(mp:0≤M)
    (bb:(n:ℝ)⁻¹≤β)(bnd:∀x,0≤r x ∧ h*r x≤B)
    (xbound:∀x,‖X x‖≤r x)(dbound:∀x,‖D x‖≤J*(r x)^2)
    (ix:∀j,Integrable (fun x=>X x j) μ)(ixd:∀j,Integrable (fun x=>D x j) μ)
    (xc:∀j,∫x,X x j ∂μ=0)(dc:∀j,∫x,D x j ∂μ=0)
    (m₂:(n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M)(m₄:(n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β)
    (ξ:V k):
    let y:=1+sqrt (rowEnergy ξ)
    let G:=(n:ℂ)*(∫x,(src X h ξ x)^2/2 ∂μ)
    let H:=(k:ℝ)*(B+J*B^2)
    let K:=centralConstant B H ((k:ℝ)*J) M
    16*K^2*β*y^6≤1→
    ‖((∫x,Complex.exp ((h:ℂ)*contourLoad (physicalRow X D 1 h) 1 ξ x) ∂μ)^n+
       (∫x,Complex.exp ((h:ℂ)*contourLoad (physicalRow X D (-1) h) 1 ξ x) ∂μ)^n)/2-
        Complex.exp G‖≤Real.exp G.re*((20*Real.exp 1+1)*K^2*β*y^6):=by
  intro y G H K small
  have kp:0≤(k:ℝ):=Nat.cast_nonneg _
  have Jp:0≤J:=zero_le_one.trans jp
  have yp:1≤y:=by dsimp [y];linarith only [sqrt_nonneg (rowEnergy ξ)]
  have y0:0≤y:=zero_le_one.trans yp
  let t:=fun x=>h*r x
  let U:=src X h ξ
  let S:=src D (h^2) ξ
  have um:Measurable U:=measurable_const.mul (contourLoad_measurable X xm 1 ξ)
  have sm:Measurable S:=measurable_const.mul (contourLoad_measurable D dm 1 ξ)
  have u(x):‖U x‖≤(k*J*y)*t x:=by
    have v:=source_bound X h ξ x
    rw [abs_of_nonneg hp] at v
    have eq:=mul_le_mul_of_nonneg_left (xbound x) hp
    have f:=mul_le_mul_of_nonneg_left eq (mul_nonneg kp y0)
    change ‖U x‖≤(k:ℝ)*y*(h*‖X x‖) at v
    apply (v.trans f).trans
    dsimp only [t]
    have pos:0≤(k:ℝ)*y*(h*r x):=mul_nonneg (mul_nonneg kp y0) (mul_nonneg hp (bnd x).1)
    exact (le_mul_of_one_le_right pos jp).trans_eq (by ring)
  have sb (x):‖S x‖≤(k*J*y)*(t x)^2:=by
    have v:=source_bound D (h^2) ξ x
    rw [abs_of_nonneg (sq_nonneg _)] at v
    have f:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dbound x) (sq_nonneg h)) (mul_nonneg kp y0)
    exact (v.trans f).trans_eq (by dsimp [t,y];ring)
  have rt(x):|(U x).re|≤(k:ℝ)*B:=by
    have w:=source_bound X h (0:V k) x
    rw [show rowEnergy (0:V k)=0 by simp [rowEnergy],sqrt_zero,add_zero,mul_one,abs_of_nonneg hp] at w
    have a:|(src X h ξ x).re|=|(src X h (0:V k) x).re|:=by rw [source_real,source_real]
    change |(src X h ξ x).re|≤_;rw [a]
    exact (Complex.abs_re_le_norm _).trans (w.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (xbound x) hp).trans (bnd x).2) kp))
  have st(x):|(S x).re|≤(k:ℝ)*J*B^2:=by
    have w:=source_bound D (h^2) (0:V k) x
    rw [show rowEnergy (0:V k)=0 by simp [rowEnergy],sqrt_zero,add_zero,mul_one,abs_of_nonneg (sq_nonneg _)] at w
    have a:|(src D (h^2) ξ x).re|=|(src D (h^2) (0:V k) x).re|:=by rw [source_real,source_real]
    change |(src D (h^2) ξ x).re|≤_;rw [a]
    have f:=mul_le_mul_of_nonneg_left (dbound x) (sq_nonneg h)
    have g:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hp (bnd x).1) (bnd x).2 2) Jp
    exact (Complex.abs_re_le_norm _).trans (w.trans (by nlinarith only [mul_le_mul_of_nonneg_left f kp,mul_le_mul_of_nonneg_left g kp]))
  have rb(x):(U x+S x).re≤H ∧ (-U x+S x).re≤H:=by
    rw [add_re,add_re,neg_re];dsimp only [H];constructor <;> nlinarith only [(abs_le.mp (rt x)).1,(abs_le.mp (rt x)).2,(abs_le.mp (st x)).2]
  have g:=true_paired_central_band μ U S t um sm (measurable_const.mul rm) n hn (mul_nonneg kp Jp) bp (by dsimp [H];positivity) mp yp bb
    (ae_of_all _ fun x=>mul_nonneg hp (bnd x).1) (ae_of_all _ fun x=>(bnd x).2) (ae_of_all _ u) (ae_of_all _ sb) (ae_of_all _ rb)
    (source_center μ X ix xc h ξ) (source_center μ D ixd dc (h^2) ξ) m₂ m₄ small
  simpa only [U,S,source_scale,ofReal_one,one_mul,ofReal_neg,neg_one_mul] using g

#print axioms actual_rows_central
end SelfNormalized.EmpiricalCube
