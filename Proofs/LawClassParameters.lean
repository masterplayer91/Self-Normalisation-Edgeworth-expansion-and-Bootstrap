import FixedLawEmpiricalRates
open Real MeasureTheory Finset Set Filter Metric
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification
set_option maxHeartbeats 500000

/-- For a fixed finite-dimensional correlation matrix, positive definiteness
supplies the two spectral constants in the class-uniform theorem. -/
theorem correlation_bounds_of_positive {p:ℕ}(P:RowLaw p)
    (pd:∀x:Vec p,x≠0→0<∑i,∑j,x i*popCorrelation P i j*x j):
    ∃κ K:ℝ,0<κ ∧ 0<K ∧ correlationInterval P κ K:=by
  let Q:=fun x:Vec p=>∑i,∑j,x i*popCorrelation P i j*x j
  let V:=fun x:Vec p=>∑i,x i^2
  have Vp(x:Vec p)(xn:x≠0):0<V x:=by
    obtain ⟨i,hi⟩:∃i:Fin p,x i≠0:=by by_contra! h;exact xn (funext h)
    exact sum_pos' (fun j _=>sq_nonneg (x j)) ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩
  let U:=sphere (0:Vec p) 1
  have comp:IsCompact U:=isCompact_sphere ..
  have nonzero{x:Vec p}(hx:x∈U):x≠0:=by intro h;subst x;simpa [U] using hx
  have cq:Continuous Q:=by unfold Q;fun_prop
  have cv:Continuous V:=by unfold V;fun_prop
  let f:=fun x:Vec p=>Q x / V x
  have cf:ContinuousOn f U:=cq.continuousOn.div cv.continuousOn (fun x hx=>(Vp x (nonzero hx)).ne')
  have find(x:Vec p)(xn:x≠0): (‖x‖⁻¹ • x)∈U:=by
    change dist _ 0=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr xn)]
  by_cases ne:U.Nonempty
  · obtain ⟨l,hl,low⟩:=comp.exists_isMinOn ne cf
    obtain ⟨r,hr,high⟩:=comp.exists_isMaxOn ne cf
    have pos(v:Vec p)(hv:v∈U):0<f v:=div_pos (pd v (nonzero hv)) (Vp v (nonzero hv))
    refine ⟨f l,f r,pos l hl,pos r hr,?_⟩
    intro x
    change f l*V x≤Q x ∧ Q x≤f r*V x
    by_cases xn:x=0
    · subst x;simp [V,Q]
    let c:=‖x‖⁻¹
    have cp:c≠0:=inv_ne_zero (norm_ne_zero_iff.mpr xn)
    have eq:f (c • x)=f x:=by
      have q:Q (c • x)=c^2*Q x:=by unfold Q; simp only [Pi.smul_apply,smul_eq_mul,mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
      have v:V (c • x)=c^2*V x:=by unfold V;simp only [Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]
      dsimp only [f];rw [q,v];field_simp [cp,(Vp x xn).ne'];ring
    have lo:f l≤f x:=eq ▸ low (find x xn)
    have hi:f x≤f r:=eq ▸ high (find x xn)
    exact ⟨(le_div_iff₀ (Vp x xn)).mp lo,(div_le_iff₀ (Vp x xn)).mp hi⟩
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro x
    by_cases xn:x=0
    · subst x;simp
    · exact (ne ⟨_,find x xn⟩).elim

theorem finite_sixth_class {p:ℕ}(P:RowLaw p)
    (mom:∀i,Integrable (fun x:Vec p=>|x i/popSD P i|^(6:ℝ)) (P:Measure (Vec p))):
    ∃M:ℝ,0≤M ∧ scaledMoment P 6 M:=by
  let f:=fun i=>∫x:Vec p,|x i/popSD P i|^(6:ℝ) ∂(P:Measure (Vec p))
  have nn(i):0≤f i:=integral_nonneg (fun x=>rpow_nonneg (abs_nonneg _) _)
  exact ⟨∑i,f i,sum_nonneg (fun i _=>nn i),fun i=>⟨mom i,single_le_sum (fun j _=>nn j) (mem_univ i)⟩⟩

end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.correlation_bounds_of_positive
