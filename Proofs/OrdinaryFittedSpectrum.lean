import OrdinaryRegularFit
import SpectralTaylor
import ScatterGapAlgebra
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalPrice EmpiricalGaussian

theorem normalized_cov {n p:ℕ}[NeZero n](x:Rows n p):
    correl (standardizedFitted x (varianceScale x))=CubeDensityChart.corrEntries (inSample x):=by
  ext i j;rw [fitted_correlation];dsimp only [CubeDensityChart.corrEntries,standardized,varianceScale,Matrix.of_apply];ring

theorem scatter_cov_spectrum {p:ℕ}(P:RowLaw p){κ K:ℝ}(sp:spectralBounds P κ K):spectrum (correl P) κ K:=by
  intro v;simpa only [OperatorCylinder.qsize,GaussianOrthant.bil,←mul_assoc] using sp v

theorem center_spectral_class {p:ℕ}[NeZero p](P:RowLaw p){M κ K η a:ℝ}
    (std:standardRows P)(mom:momentBound P 3 M)(spec:spectralBounds P κ K)(ep:0<η)(al:a∈Icc η (1-η)):
    ((correl P,a):Entries p×ℝ)∈spectralClass p κ K η 1:=by
  have nR:‖correl P‖≤1:= (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i=>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun j=>by simpa only [Real.norm_eq_abs] using correlation_entry_le_one P std mom i j))
  have na:‖a‖≤1:=by rw [Real.norm_eq_abs,abs_of_nonneg (ep.le.trans al.1)];linarith only [al.2,ep]
  exact ⟨by simpa only [Prod.norm_def,max_le_iff] using And.intro nR na,al,
     (fun i j=>by unfold correl;simp only [mul_comm]),(fun i=>(std i).2),scatter_cov_spectrum P spec⟩

theorem fitted_spectrum {p n:ℕ}[NeZero p][NeZero n](P:RowLaw p){M κ K e:ℝ}
    (std:standardRows P)(mom:momentBound P 3 M)(spec:spectralBounds P κ K)
    (ep:0≤e)(small:36*(p:ℝ)*e≤κ/2)(x:Rows n p)(floor:∀i,1/4 ≤ inSample x i i)
    (close:∀i j,|inSample x i j-correl P i j|≤e):
    spectralBounds (standardizedFitted x (varianceScale x)) (κ/2) (K+κ/2):=by
  let B:=correl (standardizedFitted x (varianceScale x))
  have entry(i j):|B i j-correl P i j|≤36*e:=by
    have bd:=normalize_matrix (correl P) (inSample x) (by norm_num:0<(1/4:ℝ)) (by norm_num:0≤(1:ℝ)) ep
      (fun i=>by change 1/4≤correl P i i;rw [(std i).2];norm_num) floor (correlation_entry_le_one P std mom) close i j
    have orig:standardized (correl P) i j=correl P i j:=by simp [standardized,(std i).2,(std j).2]
    rw [orig] at bd;norm_num at bd
    dsimp only [B];rw [normalized_cov];exact bd
  intro v
  have d:=EmpiricalReservoir.form_dev B (correl P) v (e:=36*e) (by positivity) entry
  let u:=EmpiricalReservoir.energy v
  have up:0≤u:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have Rsp:=spec v
  change κ*u≤EmpiricalReservoir.form (correl P) v ∧ EmpiricalReservoir.form (correl P) v≤K*u at Rsp
  change (κ/2)*u≤EmpiricalReservoir.form B v ∧ EmpiricalReservoir.form B v≤(K+κ/2)*u
  change |EmpiricalReservoir.form B v-EmpiricalReservoir.form (correl P) v|≤(p:ℝ)*(36*e)*u at d
  constructor <;> nlinarith only [Rsp.1,Rsp.2,(abs_le.mp d).1,(abs_le.mp d).2,mul_le_mul_of_nonneg_right small up]

/-- Simple choices of constants keep the same event within an arbitrarily
small neighborhood required by a spectral estimate, a Taylor expansion, or a
central quantile bracket. -/
theorem choose_radius {u:ℝ}(up:0<u):∃r:ℝ,0<r ∧ r≤1/32 ∧ sqrt (2*r)+2*r≤u:=by
  let q:=min (1/4:ℝ) (u/2)
  have q0:0<q:=lt_min (by norm_num) (by positivity)
  have q1:q≤1/4:=min_le_left ..;have qu:q≤u/2:=min_le_right ..
  refine ⟨q^2/2,by positivity,?_,?_⟩
  · nlinarith only [pow_le_pow_left₀ q0.le q1 2]
  · rw [show 2*(q^2/2)=q^2 by ring,sqrt_sq q0.le]
    nlinarith only [mul_le_mul_of_nonneg_left q1 q0.le,qu,q0.le]

end SelfNormalized.OrdinaryCLT
