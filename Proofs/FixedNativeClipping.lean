import FixedNativeFaces
open MeasureTheory Set Real Filter
open scoped BigOperators Topology symmDiff
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments EndpointVariance ProjectedSandwich CoarseSample

/-- The trivial coupling that pays for any marked row, used on bounded faces. -/
private theorem crude_clip {p n} (P:RowLaw p) (t:ℝ) (S:Set (Vec p)):
    (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real (trueEvent S ∆ cutEvent t S)≤n*(P:Measure (Vec p)).real (rowMarks t):=by
  let μ:Measure (Vec p):=P
  let ω:=Measure.pi fun _:Fin n=>μ
  let W(i:Fin n):Set (Rows n p):=(fun z=>z i)⁻¹' rowMarks t
  have bm:MeasurableSet (rowMarks (p:=p) t):=by
    have id:rowMarks (p:=p) t=⋃i:Fin p,{x:Vec p|t<abs (x i)}:=by ext x;simp [rowMarks]
    rw [id];exact MeasurableSet.iUnion fun i=>measurableSet_lt measurable_const (measurable_pi_apply i).abs
  have cover:(trueEvent S ∆ cutEvent (n:=n) t S)⊆⋃i,W i:=by
    intro x dx;by_contra fail
    have eq:(fun i=>coordinateClip t (x i))=x:=by
      funext i j;apply if_pos;exact le_of_not_gt fun bad=>fail (mem_iUnion.mpr ⟨i,j,bad⟩)
    rcases dx with ⟨left,right⟩|⟨right,left⟩
    · apply right;simpa only [cutEvent,mem_setOf_eq,eq] using left
    · apply left;simpa only [cutEvent,mem_setOf_eq,eq] using right
  haveI:IsProbabilityMeasure μ:=P.2
  haveI:IsProbabilityMeasure ω:=Measure.pi.instIsProbabilityMeasure _
  have each(i:Fin n):ω.real (W i)=μ.real (rowMarks t):=by
    cases n with
    | zero=>exact Fin.elim0 i
    | succ l=>
      haveI : IsProbabilityMeasure (Measure.pi fun _:Fin l=>μ):=Measure.pi.instIsProbabilityMeasure _
      have eq:W i=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (l+1)=>Vec p) i)⁻¹' (rowMarks t ×ˢ (univ:Set (Fin l→Vec p))):=by ext x;simp [W]
      rw [eq,measureReal_def,(measurePreserving_piFinSuccAbove (fun _:Fin (l+1)=>μ) i).measure_preimage (bm.prod MeasurableSet.univ).nullMeasurableSet,Measure.prod_prod];simp [Measure.real]
  exact (measureReal_mono (μ:=ω) cover).trans ((measureReal_iUnion_fintype_le W).trans_eq (by simp [each,μ]))

def nativeRawBudget (p:ℕ)(M:ℝ):=p*M*(81+128*exp (2*endpointDecay M)/(endpointDecay M)^2)+(p*M)^2

/-- Fixed-dimensional native deletion, for an arbitrary decision which forces
coordinate j beyond the positive threshold and arbitrary atoms. -/
theorem raw_native_clipping {p n:ℕ}(nn:2≤n)(P:RowLaw p)(j:Fin p)(S:Set (Vec p)){t q M:ℝ}
    (q3:3≤q)(q4:q≤4)(m0:0≤M)(mom:momentBound P q M)(std:standardRows P)
    (t0:0≤t)(hmax:1+t≤(n:ℝ)^(1/64:ℝ))(forces:∀x∈S,t≤x j):
    let τ:=((sqrt n)⁻¹*(1+t))⁻¹
    (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real (trueEvent S ∆ cutEvent τ S)≤nativeRawBudget p M*(n:ℝ)^(1-q/2):=by
  intro τ
  let N:ℝ:=n;let h:=1+t;let β:=N^(1-q/2);let D:=(P:Measure (Vec p)).real (rowMarks τ)
  let V:ℝ:=p*M; let c:=endpointDecay M
  have cp:0<c:=endpointDecay_pos m0
  have h1:1≤h:=by dsimp [h];linarith
  have hp:0<h:=by linarith
  have n1:1≤N:=by dsimp [N];exact_mod_cast (show 1≤n by omega)
  have np:0<N:=by linarith
  have bp:0≤β:=rpow_nonneg np.le _
  have d0:0≤D:=measureReal_nonneg
  have v0:0≤V:=by dsimp [V];positivity
  have tp:0<τ:=by dsimp only [τ];exact inv_pos.mpr (mul_pos (inv_pos.mpr (sqrt_pos.mpr np)) hp)
  have rn: N*(sqrt N)⁻¹^q=β:=by
    dsimp only [β];rw [sqrt_eq_rpow,inv_rpow (rpow_nonneg np.le _),←rpow_mul np.le,←rpow_neg np.le]
    calc N*N^(-(1/2*q):ℝ)=N^(1:ℝ)*N^(-(1/2*q):ℝ):=by rw [rpow_one]
         _=N^(1-q/2):=by rw [←rpow_add np];congr 1;ring
  have hq:h^q≤h^4:=by rw [←rpow_natCast h 4];exact rpow_le_rpow_of_exponent_le h1 (by exact_mod_cast q4)
  have md:N*D≤V*β*h^4:=by
    have u:=mul_le_mul_of_nonneg_left (mark_bound P (by linarith:q>0) tp mom) np.le
    change N*D≤N*(p*(M/(((sqrt N)⁻¹*h)⁻¹)^q)) at u
    rw [inv_rpow (by positivity),div_inv_eq_mul,mul_rpow (by positivity) hp.le] at u
    apply u.trans
    calc N*(p*(M*((sqrt N)⁻¹^q*h^q)))=V*(N*(sqrt N)⁻¹^q)*h^q:=by dsimp [V];ring
         _≤_:=by rw [rn];exact mul_le_mul_of_nonneg_left hq (mul_nonneg v0 bp)
  have b8:β*h^8≤1:=by
    have b1:β≤N^(-(1/2):ℝ):=rpow_le_rpow_of_exponent_le n1 (by linarith)
    have hb:=pow_le_pow_left₀ hp.le hmax 8
    calc _≤N^(-(1/2):ℝ)*(N^(1/64:ℝ))^8:=mul_le_mul b1 hb (pow_nonneg hp.le _) (rpow_nonneg np.le _)
         _≤1:=by rw [←rpow_mul_natCast np.le,←rpow_add np];apply rpow_le_one_of_one_le_of_nonpos n1;norm_num
  have sqmd:(N*D)^2≤V^2*β:=by
    calc (N*D)^2≤(V*β*h^4)^2:=pow_le_pow_left₀ (mul_nonneg np.le d0) md 2
         _=(V^2*β)*(β*h^8):=by ring
         _≤_:=mul_le_of_le_one_right (mul_nonneg (sq_nonneg V) bp) b8
  have ep:0≤128*exp (2*c)/c^2:=by positivity
  by_cases tail:2≤t
  · obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have mm: (m:ℝ)≤N:=by dsimp [N];norm_num
    have raw:=cross_coordinate_truncation P j S tail (by omega:0<m) q3 m0 mom std forces (τ:=τ)
    change _≤N*D*(4*exp (-c*(t^2-2))+m*D) at raw
    have hc: h≤2*t:=by dsimp [h];linarith
    have ee: h^4*(4*exp (-c*(t^2-2)))≤128*exp (2*c)/c^2:=by
      have v:=Real.pow_div_factorial_le_exp (c*t^2) (mul_nonneg cp.le (sq_nonneg _)) 2
      norm_num [Nat.factorial] at v
      have e: t^4*exp (-(c*t^2))≤2/c^2:=by
        rw [exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (sq_pos_of_pos cp)]
        nlinarith only [v]
      rw [show -c*(t^2-2)=-(c*t^2)+2*c by ring,exp_add]
      calc h^4*(4*(exp (-(c*t^2))*exp (2*c)))≤(2*t)^4*(4*(exp (-(c*t^2))*exp (2*c))):=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hc _) (by positivity)
           _=(64*exp (2*c))*(t^4*exp (-(c*t^2))):=by ring
           _≤_:=by apply (mul_le_mul_of_nonneg_left e (by positivity :0≤64*exp (2*c))).trans_eq;ring
    have cd: (N*D)*(m*D)≤(N*D)^2:=by simpa only [sq] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mm d0) (mul_nonneg np.le d0)
    have mm1:=mul_le_mul_of_nonneg_right md (show 0≤4*exp (-c*(t^2-2)) by positivity)
    have mm2:=mul_le_mul_of_nonneg_left ee (mul_nonneg v0 bp)
    change _≤(V*(81+128*exp (2*c)/c^2)+V^2)*β
    apply raw.trans
    let W:=128*exp (2*c)/c^2
    change V*β*(h^4*(4*exp (-c*(t^2-2))))≤V*β*W at mm2
    have mm3 : N*D*(4*exp (-c*(t^2-2)))≤V*β*W := mm1.trans (by simpa only [mul_assoc] using mm2)
    change N*D*(4*exp (-c*(t^2-2))+m*D)≤(V*(81+W)+V^2)*β
    rw [mul_add];apply (add_le_add mm3 (cd.trans sqmd)).trans
    nlinarith only [mul_nonneg v0 bp]
  · have hsmall:h^4≤81:=by simpa only [show (3:ℝ)^4=81 by norm_num] using pow_le_pow_left₀ hp.le (show h≤3 by dsimp [h];linarith) 4
    apply (crude_clip P τ S).trans (md.trans _)
    change _≤(V*(81+128*exp (2*c)/c^2)+V^2)*β
    let W:=128*exp (2*c)/c^2
    change 0≤W at ep
    change V*β*h^4≤(V*(81+W)+V^2)*β
    apply (mul_le_mul_of_nonneg_left hsmall (mul_nonneg v0 bp)).trans
    nlinarith only [mul_nonneg (mul_nonneg v0 bp) ep,mul_nonneg (sq_nonneg V) bp]
end SelfNormalized.FixedDimension
