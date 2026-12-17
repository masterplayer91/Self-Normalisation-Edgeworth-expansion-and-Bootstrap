import SelfNormalized.Section838StripCoord
import O41Mills
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 1220000
-- One-sided Laplace estimate. OrdinaryWildThreeHalves.lean 14381--14431.
def coordinateEmpiricalSquare {p n:ℕ} (j:Fin p) (x:Rows n p):ℝ:=(∑i,x i j^2)/n
theorem lower_empirical_square {n p:ℕ} [NeZero n] (P:ProbabilityMeasure (Vec p)) {M κ K:ℝ}
    (data:dataClass P M κ K) (j:Fin p) {d:ℝ} (dn:0≤d):
    (Base.sample P n).real {x|coordinateEmpiricalSquare j x≤1-d}≤exp (-(n:ℝ)*d^2/(4*(1+M))):=by
  let μ:Measure (Vec p):=P
  let X:=fun x:Vec p=>x j
  let S:=fun x:Rows n p=>∑i,(x i j)^2
  have mn:0≤M:=(integral_nonneg (μ:=μ) (fun x=>show 0≤x j^4 by positivity)).trans (data.1 j).2.2.2
  have vp:0<1+M:=by positivity
  let b:=d/(2*(1+M))
  have bn:0≤b:=by dsimp only [b];positivity
  have xm:Measurable X:=measurable_pi_apply _
  have xi:Integrable (fun x=>X x^2) μ:=by
    apply ((integrable_const (1:ℝ)).add (data.1 j).2.2.1).mono' (xm.pow_const 2).aestronglyMeasurable
    filter_upwards with x;change |x j^2|≤1+x j^4;rw [abs_of_nonneg (sq_nonneg _)];nlinarith only [sq_nonneg (x j^2-1)]
  have cap{z:ℝ}(zn:0≤z):exp (-z)≤1-z+z^2:=by
    rw [Real.exp_neg]
    have dpos:0<1+z:=by positivity
    have hi:1+z≤exp z:=(add_comm ..).le.trans (Real.add_one_le_exp _)
    apply (inv_anti₀ dpos hi).trans
    apply (inv_le_iff_one_le_mul₀ dpos).mpr
    nlinarith only [pow_nonneg zn 3]
  let f:=fun x:Vec p=>exp (-b*(X x)^2)
  have fm:Measurable f:=by dsimp only [f];fun_prop
  have ub(x):f x≤1:=exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr bn) (sq_nonneg _))
  have fi:Integrable f μ:=int_bdd μ fm (fun x=>by rw [abs_of_pos (show 0<f x from exp_pos _)];exact ub x)
  have row(x):f x≤1+(-b)*(X x)^2+b^2*(X x)^4:=by
    have z:=cap (mul_nonneg bn (sq_nonneg (X x)));dsimp only [f];rw [←neg_mul] at z;exact z.trans_eq (by ring)
  have ai:Integrable (fun x=>1+(-b)*(X x)^2) μ:=(integrable_const _).add (xi.const_mul _)
  have z:=integral_mono fi (ai.add ((data.1 j).2.2.1.const_mul (b^2))) row
  change (∫x,f x ∂μ)≤∫x,(1+(-b)*(X x)^2)+b^2*(X x)^4 ∂μ at z
  rw [integral_add ai ((data.1 j).2.2.1.const_mul _),integral_add (integrable_const _) (xi.const_mul _),integral_const_mul,integral_const_mul] at z
  simp only [integral_const,measureReal_univ_eq_one,one_smul,show (∫x,(X x)^2 ∂μ)=1 from (data.1 j).2.1,mul_one] at z
  have one:(∫x,f x ∂μ)≤exp (-b+b^2*M):=z.trans (le_trans (by linarith only [mul_le_mul_of_nonneg_left (data.1 j).2.2.2 (sq_nonneg b)]) (Real.add_one_le_exp _))
  have gm:Measurable S:=by unfold S;fun_prop
  have gi:Integrable (fun x=>exp (-b*S x)) (Base.sample P n):=int_bdd _ (measurable_const.mul gm).exp (V:=1) (fun x=>by
    rw [abs_of_pos (exp_pos _)];exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr bn) (Finset.sum_nonneg fun i _=>sq_nonneg _)))
  have ch:=measure_le_le_exp_mul_mgf (μ:=Base.sample P n) (X:=S) ((n:ℝ)*(1-d)) (neg_nonpos.mpr bn) gi
  let ms:=fun _:Fin n=>(⟨μ⟩:MeasureSpace (Vec p))
  have iid:=@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>Vec p) (fun _=>f) ms (fun _=>inferInstanceAs (SigmaFinite μ))
  change (∫w,∏i,f (w i) ∂Base.sample P n)=∏_:Fin n,∫x,f x ∂μ at iid
  have mg:mgf S (Base.sample P n) (-b)≤exp ((n:ℝ)*(-b+b^2*M)):=by
    have id(x):exp (-b*S x)=∏i,f (x i):=by dsimp only [S,f,X];rw [Finset.mul_sum,Real.exp_sum]
    unfold mgf;simp_rw [id];rw [iid,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (integral_nonneg fun _=>exp_nonneg _) one _
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have sub:{x:Rows n p|coordinateEmpiricalSquare j x≤1-d}⊆{x|S x≤(n:ℝ)*(1-d)}:=by
    intro x hx;change S x/n≤1-d at hx;exact ((div_le_iff₀ np).mp hx).trans_eq (mul_comm ..)
  apply ((measureReal_mono sub).trans ch).trans ((mul_le_mul_of_nonneg_left mg (exp_nonneg _)).trans _)
  rw [←Real.exp_add];apply exp_le_exp.mpr
  have id:-(-b)*((n:ℝ)*(1-d))+(n:ℝ)*(-b+b^2*M)= -(n:ℝ)*d^2/(4*(1+M))-(n:ℝ)*b^2:=by dsimp only [b];field_simp [vp.ne'];ring
  rw [id];linarith only [mul_nonneg np.le (sq_nonneg b)]

#print axioms lower_empirical_square
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
