import PackedNormalLaw
import PriceVariation
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.GaussianReference
open Experiments Specification EmpiricalGaussian OperatorCylinder ProjectedSandwich CubeDensityChart

theorem sup_energy {p:ℕ}(x:Vec p):‖x‖^2≤qsize x:=by
  have nn:0≤qsize x:=sum_nonneg (fun i _=>sq_nonneg (x i))
  have a:‖x‖≤sqrt (qsize x):=by
    apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2;intro i
    rw [Real.norm_eq_abs];apply le_sqrt_of_sq_le
    rw [sq_abs];exact single_le_sum (fun j _=>sq_nonneg (x j)) (mem_univ i)
  calc _≤(sqrt (qsize x))^2:=pow_le_pow_left₀ (norm_nonneg _) a 2
       _=qsize x:=sq_sqrt nn

theorem normal_precision_class {p:ℕ}(V:Mat p){κ Λ:ℝ}(kp:0<κ)(lp:0<Λ)
   (spec:spectrum (V*V.transpose) κ Λ):
    ∃H:Mat p,H*(V*V.transpose)=1 ∧ entriesNorm H≤κ⁻¹ ∧
      ∀x:Vec p,Λ⁻¹*‖x‖^2≤GaussianOrthant.bil H x x:=by
  let R:=V*V.transpose
  let H:=R⁻¹
  obtain ⟨iv,_,lo,hi⟩:=GaussianOrthant.covariance_precision_bounds R (EmpiricalPrice.sym_gram V) kp lp
      (fun x=>(spec x).1) (fun x=>(spec x).2)
  refine ⟨H,iv,?_,fun x=>(mul_le_mul_of_nonneg_left (sup_energy x) (inv_pos.mpr lp).le).trans (lo x)⟩
  have p0:0≤κ⁻¹:=(inv_pos.mpr kp).le
  unfold entriesNorm
  apply (pi_norm_le_iff_of_nonneg p0).2;intro i
  apply (pi_norm_le_iff_of_nonneg p0).2;intro j
  have a:=inverse_energy R H iv kp (fun x=>(spec x).1) (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at a
  have e:qsize (Pi.single j 1)=1:=by
    unfold qsize
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ ne;simp [Pi.single_eq_of_ne ne]
    · simp
  rw [e,mul_one] at a
  have sq:(H i j)^2≤qsize (H.transpose j):=single_le_sum (fun u _=>sq_nonneg (H.transpose j u)) (mem_univ i)
  change |H i j|≤_
  rw [←sq_le_sq₀ (abs_nonneg _) p0,sq_abs];exact sq.trans a

/-- The factor of a majority of the original Gaussian rows has a uniformly
conditioned precision whenever the population factor does. -/
theorem scaled_spectrum {p:ℕ}(A:Mat p){κ Λ t:ℝ}(kp:0<κ)(lp:0<Λ)
    (sp:spectrum (A*A.transpose) κ Λ)(lo:1/4≤t^2)(hi:t^2≤1):
    spectrum ((t • A)*(t • A).transpose) (κ/4) Λ:=by
  have gram:((t • A)*(t • A).transpose)=t^2 • (A*A.transpose):=by
    rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  intro x
  have sc:GaussianOrthant.bil ((t • A)*(t • A).transpose) x x=t^2*GaussianOrthant.bil (A*A.transpose) x x:=by
    rw[gram];unfold GaussianOrthant.bil
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  rw [sc]
  have non:0≤qsize x:=sum_nonneg (fun i _=>sq_nonneg (x i))
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left (sp x).1 (sq_nonneg t))
    nlinarith only [mul_le_mul_of_nonneg_right lo (mul_nonneg kp.le non)]
  · apply le_trans (mul_le_mul_of_nonneg_left (sp x).2 (sq_nonneg t)) (mul_le_of_le_one_left (mul_nonneg lp.le non) hi)
end SelfNormalized.GaussianReference
#print axioms SelfNormalized.GaussianReference.normal_precision_class
#print axioms SelfNormalized.GaussianReference.scaled_spectrum
