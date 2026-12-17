import FiniteGaussianKernel
import UniformImage
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory Real Set Finset Metric
open scoped BigOperators ContDiff
noncomputable section
namespace SelfNormalized.GaussianReference
open Experiments Specification CubeDensityChart ShapeInverse
private def exponent (p:ℕ)(z:Entries p × Vec p):ℝ:=
    -(GaussianOrthant.bil z.1 z.2 z.2)/2
private theorem exponent_smooth (p r:ℕ):ContDiff ℝ r (exponent p):=by
  unfold exponent GaussianOrthant.bil
  apply ContDiff.div_const
  apply ContDiff.neg
  apply ContDiff.sum;intro i _
  apply ContDiff.sum;intro j _
  exact ((contDiff_apply ℝ ℝ i).comp contDiff_snd).mul ((((contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Vec p) i).comp contDiff_fst))).mul ((contDiff_apply ℝ ℝ j).comp contDiff_snd))

/-- A uniform Schwartz bound for all spatial derivatives of Gaussian shapes
whose precision ranges over a bounded and uniformly positive family. -/
theorem gaussian_shape_jet (p r k:ℕ){B l:ℝ}(bp:0 ≤ B)(lp:0<l):
    ∃C:ℝ,0 ≤ C ∧ ∀H:Entries p,‖H‖ ≤ B→(∀x:Vec p,l*‖x‖^2 ≤ GaussianOrthant.bil H x x)→
    ∀x (j:ℕ),j ≤ r→‖iteratedFDeriv ℝ j (CubeDensityChart.shape H) x‖ ≤ C*decay k x:=by
  let S:=closedBall (0:Entries p × Vec p) (max B 1)
  have sm:=exponent_smooth p r
  choose Cs ub using fun j:Fin (r+1)=> (isCompact_closedBall (0:Entries p × Vec p) (max B 1)).exists_bound_of_continuousOn
    ((sm.continuous_iteratedFDeriv (by exact_mod_cast (show j.val ≤ r by omega))).continuousOn)
  let C:=1+∑j:Fin (r+1),|Cs j|
  have c1:1 ≤ C:=by dsimp [C];linarith [sum_nonneg (s:=Finset.univ) (fun j (_:j∈Finset.univ)=>abs_nonneg (Cs j))]
  have c0:0 ≤ C:=zero_le_one.trans c1
  let K:=2*r+k
  let L:ℝ:=r.factorial*C^r*exp ((K:ℝ)^2/(2*l))
  refine ⟨L,by dsimp [L];positivity,?_⟩
  intro H hB lower x j jr
  let u:=1+‖x‖
  have u1:1 ≤ u:=by dsimp [u];linarith [norm_nonneg x]
  have up:0<u:=zero_lt_one.trans_le u1
  let A:Vec p→L[ℝ](Entries p×Vec p):=(0:Vec p→L[ℝ]Entries p).prod (u⁻¹ • ContinuousLinearMap.id ℝ (Vec p))
  have ai:‖A‖ ≤ 1:=by
    apply A.opNorm_le_bound zero_le_one;intro z
    simp [A,Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr up.le)]
    rw [abs_of_pos up];exact mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ up).mpr u1)
  have av(y:Vec p): (H,0)+A y=(H,u⁻¹ • y):=by simp [A]
  have eqp:(fun y=>exponent p (H,y))=fun y=>u^2 • exponent p ((H,0)+A y):=by
    funext y;rw [av]
    have b:GaussianOrthant.bil H (u⁻¹ • y) (u⁻¹ • y)=u⁻¹^2*GaussianOrthant.bil H y y:=by
      unfold GaussianOrthant.bil;simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _;ring
    unfold exponent;rw [b];simp only [smul_eq_mul];field_simp;ring
  have cs(j:ℕ)(hr:j ≤ r):Cs ⟨j,by omega⟩ ≤ C:=by
    have a:=single_le_sum (s:=Finset.univ) (f:=fun i:Fin (r+1)=>|Cs i|) (fun z _=>abs_nonneg _) (mem_univ (⟨j,by omega⟩:Fin (r+1)))
    dsimp only [C];linarith [le_abs_self (Cs (⟨j,by omega⟩:Fin (r+1)))]
  have hx:((H,0)+A x)∈S:=by
    rw [av];change (H,u⁻¹ • x)∈closedBall 0 (max B 1)
    rw [mem_closedBall_zero_iff,Prod.norm_def];apply max_le (hB.trans (le_max_left ..))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr up),←div_eq_inv_mul]
    apply le_trans _ (le_max_right B 1);apply (div_le_one up).mpr;dsimp [u];linarith
  have jets(i:ℕ)(ip:1 ≤ i)(ij:i ≤ j):‖iteratedFDeriv ℝ i (fun y=>exponent p (H,y)) x‖ ≤ (C*u^2)^i:=by
    have ir:=ij.trans jr
    let f:=fun y=>exponent p ((H,0)+A y)
    have fs:ContDiff ℝ r f:=sm.comp (contDiff_const.add A.contDiff)
    have b:=affine_jet_norm ir (exponent p) sm A ai (H,0) x
    have cc:=ub (⟨i,by omega⟩:Fin (r+1)) _ hx
    rw [eqp,iteratedFDeriv_const_smul_apply' (fs.contDiffAt.of_le (by exact_mod_cast ir))]
    apply (ContinuousMultilinearMap.opNorm_smul_le (u^2) (iteratedFDeriv ℝ i f x)).trans
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg u)]
    calc _ ≤ u^2*C:=mul_le_mul_of_nonneg_left ((b.trans cc).trans (cs _ ir)) (sq_nonneg _)
         _ ≤ (C*u^2)^i:=by rw [mul_comm];simpa using pow_le_pow_right₀ (show 1 ≤ C*u^2 by nlinarith [one_le_pow₀ u1 (n:=2),mul_le_mul_of_nonneg_right c1 (sq_nonneg u)]) ip
  have hf:ContDiff ℝ r (fun y=>exponent p (H,y)):=sm.comp (contDiff_const.prodMk contDiff_id)
  have he(i:ℕ)(y:ℝ):‖iteratedFDeriv ℝ i exp y‖=exp y:=by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv];have e:=congrFun (iteratedDeriv_exp_const_mul i 1) y
    simpa [Real.norm_eq_abs,abs_of_pos (exp_pos y)] using congrArg norm e
  have der:=norm_iteratedFDeriv_comp_le (contDiff_exp (n:=r)) hf (by exact_mod_cast jr) x
    (fun i _=> (he i _).le) jets
  change ‖iteratedFDeriv ℝ j (exp ∘ fun y=>exponent p (H,y)) x‖ ≤ _
  apply der.trans
  rw [decay,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have fct:(j.factorial:ℝ) ≤ r.factorial:=by exact_mod_cast Nat.factorial_le jr
  have shape:exp (exponent p (H,x)) ≤ exp (-(l*‖x‖^2)/2):=by
    apply exp_le_exp.mpr;unfold exponent;linarith [lower x]
  have pe:u^K ≤ exp ((K:ℝ)*‖x‖):=by
    rw [Real.exp_nat_mul];exact pow_le_pow_left₀ up.le (by dsimp [u];linarith [Real.add_one_le_exp ‖x‖]) K
  have ne:-(l*‖x‖^2)/2+(K:ℝ)*‖x‖ ≤ (K:ℝ)^2/(2*l):=by
    apply (le_div_iff₀ (by positivity : 0<2*l)).mpr
    nlinarith only [sq_nonneg ((K:ℝ)-l*‖x‖)]
  have pp: u^(2*j+k) ≤ u^K:=pow_le_pow_right₀ u1 (by dsimp only [K];omega)
  have pc: C^j ≤ C^r:=pow_le_pow_right₀ c1 jr
  calc (j.factorial:ℝ)*exp (exponent p (H,x))*(C*u^2)^j*(1+‖x‖)^k
      = (j.factorial:ℝ)*C^j*(exp (exponent p (H,x))*u^(2*j+k)):=by
          rw [mul_pow,pow_add,pow_mul];dsimp only [u];ring
    _ ≤ (r.factorial:ℝ)*C^r*(exp (-(l*‖x‖^2)/2)*exp ((K:ℝ)*‖x‖)):=by gcongr;exact pp.trans pe
    _ ≤ L:=by rw [←Real.exp_add];exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ne) (by positivity)
end SelfNormalized.GaussianReference
#print axioms SelfNormalized.GaussianReference.gaussian_shape_jet
