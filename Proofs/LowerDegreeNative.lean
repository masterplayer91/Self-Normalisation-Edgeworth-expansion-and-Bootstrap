import FittedCubicParents
import FittedRawRankPrice
import CorrectedRowCovariance
open MeasureTheory Real Set Finset MvPolynomial
open scoped BigOperators Matrix Classical ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalCube EmpiricalReservoir EmpiricalGaussian EmpiricalCalibration OrdinaryCLT
open TrueBoundedComponent PolynomialBandShift EmpiricalFrequency

/-- A polynomial characteristic window restricts to every lower-degree frame
without loss in either frequency endpoint. -/
theorem degree_window {p k l d e:ℕ}(F:Frame p k d)(G:Frame p l e)(le:e≤d)(v:V l):
    ∃u:V k,‖u‖=‖v‖ ∧ ∀x:V p,phase F u x=phase G v x:=by
  let P:=polynomial G v;let u:=projected F P
  have same(i:Fin k)(j:Fin l)(ij:F.ex i=G.ex j):u i=v j:=by
    change coeff (F.ex i) (polynomial G v)=v j
    rw [ij,coeff_poly];simp [G.inj.eq_iff]
  have norm1:‖u‖≤‖v‖:=by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i;by_cases ii:∃j,F.ex i=G.ex j
    · obtain ⟨j,d⟩:=ii;rw [same i j d];exact norm_le_pi_norm _ _
    · have un:u i=0:=by dsimp only [u,projected,P];rw [coeff_poly];apply sum_eq_zero;intro j _;exact if_neg (fun eq=>ii ⟨j,eq.symm⟩)
      rw [un,norm_zero];exact norm_nonneg _
  have norm2:‖v‖≤‖u‖:=by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro j;obtain ⟨i,d⟩:=F.complete (G.ex j) (G.pos j) ((G.bound j).trans le)
    rw [←same i j d];exact norm_le_pi_norm _ _
  have co:coeff 0 P=0:=by dsimp only [P];rw [coeff_poly];simp [G.pos]
  have eq:polynomial F u=P:=by
    have rr:=recover F P ((poly_degree G v).trans le);rw [co,map_zero,add_zero] at rr;exact rr
  refine ⟨u,le_antisymm norm1 norm2,?_⟩
  intro x;dsimp only [phase,liftedPhase];rw [←expand_eval,←expand_eval,eq]

theorem native_quadratic_model {p n k l d:ℕ}[NeZero p][NeZero n](P:RowLaw p)
    (F:Frame p k d)(G:Frame p l 2)(hd:2≤d)(X:Vec p→Vec p)(A:Matrix (Fin p) (Fin p) ℝ)
    {B b R ρ κ K β M:ℝ}(std:standardRows P)(mom:momentBound P 4 M)
    (src:NativeInputs (n:=n) P F X A B b R ρ κ K β)(Rlo:2*maxFreq n p≤R):
    RawTrialModel (n:=n) (P:Measure (Vec p)) X (fun x=>1+‖X x‖) A G B (2+2*p) 1 b ρ κ K β:=by
  let h:=(sqrt (n:ℝ))⁻¹
  let μ:Measure (Vec p):=P
  letI:IsProbabilityMeasure μ:=P.2
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have ns:(n:ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  let r:=fun x=>1+‖X x‖
  have xm(j):MemLp (fun x=>X x j) ∞ μ:=by
    apply MemLp.of_bound (((measurable_pi_apply j).comp src.measurable).aestronglyMeasurable) (B/h)
    apply ae_of_all;intro w;apply ((norm_le_pi_norm _ j).trans (src.envelope w).2.2).trans
    apply (le_div_iff₀ hp).mpr;rw [mul_comm];exact (src.envelope w).2.1
  have change(k:ℕ):(∫x,(h*r x)^k ∂μ)=h^k*(∫x,r x^k ∂μ):=by simp only [mul_pow,integral_const_mul]
  refine ⟨src.measurable,measurable_const.add src.measurable.norm,?_,fun j=>(xm j).mono_exponent le_top,src.centered,src.gram,src.diag,src.spectrum,src.envelope,src.beta,?_,?_,?_⟩
  · rw [src.factor];apply (pi_norm_le_iff_of_nonneg zero_le_one).2;intro i
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun j=>correlation_entry_le_one P std (three_of_four P mom) i j)
  · change (n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤_
    rw [change 2,←mul_assoc,ns,one_mul];exact src.second
  · change (n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤_
    rw [change 4,show h^4=h^2*h^2 by ring,←mul_assoc,←mul_assoc,ns,one_mul];exact src.fourth
  · intro t ht
    obtain ⟨u,same,ph⟩:=degree_window F G hd t
    have bnd:u∈band b R:=⟨same.symm ▸ ht.1,same.symm ▸ ht.2.trans Rlo⟩
    exact (show (∫x,phase G t (X x) ∂μ)=(∫x,phase F u (X x) ∂μ) from integral_congr_ae (ae_of_all _ (fun x=>(ph (X x)).symm))) ▸ src.window u bnd
end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.degree_window
#print axioms SelfNormalized.EmpiricalEndpoint.native_quadratic_model
