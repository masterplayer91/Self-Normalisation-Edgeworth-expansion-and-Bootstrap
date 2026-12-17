import EmpiricalPrepivotCoverage
open MeasureTheory ProbabilityTheory Set Real Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments

/-- Every nonzero continuous homogeneous Gaussian radius realizes every positive
level. This also applies when the fitted empirical correlation is singular. -/
theorem gaussian_radius_strict {d:ℕ} (f:(Fin d→ℝ)→ℝ)
    (c:Continuous f)(sc:∀q:ℝ,0≤q → ∀z,f (q • z)=q*f z)(ne:∃v,0<f v) :
    StrictMonoOn (fun t:ℝ=>(Measure.pi (fun _:Fin d=>gaussianReal 0 1)).real {z|f z≤t}) (Ici 0):=by
  intro s s0 t t0 st
  let μ:=Measure.pi (fun _:Fin d=>gaussianReal 0 1)
  letI:Measure.IsOpenPosMeasure (gaussianReal 0 1):=(gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:NNReal)≠0)).isOpenPosMeasure
  let U:={z:Fin d→ℝ|f z∈Ioo s t}
  have ou:IsOpen U:=isOpen_Ioo.preimage c
  obtain ⟨v,vpos⟩:=ne
  have un:U.Nonempty:=by
    have sm:0≤s:=s0;have tm:0<t:=sm.trans_lt st
    refine ⟨((s+t)/(2*f v)) • v,?_⟩
    change f _∈Ioo s t
    rw [sc _ (by positivity)]
    have hi:((s+t)/(2*f v))*f v=(s+t)/2:=by field_simp;ring
    rw [hi];exact ⟨by linarith,by linarith⟩
  have pos:0<μ.real U:=ENNReal.toReal_pos (ou.measure_ne_zero μ un) (measure_ne_top _ _)
  have sub:{z|f z≤s}⊆{z|f z≤t}:=fun z h=>h.trans st.le
  have meas:MeasurableSet {z|f z≤s}:=measurableSet_le c.measurable measurable_const
  have cost:μ.real U≤μ.real ({z|f z≤t}\{z|f z≤s}):=measureReal_mono (fun z hz=>⟨hz.2.le,not_le_of_gt hz.1⟩)
  rw [measureReal_diff sub meas] at cost
  change μ.real _<μ.real _;linarith

theorem cubeRank_strict {n p:ℕ} [NeZero p] (x:Rows n p) :
    StrictMonoOn (cubeRank x) (Ici 0):=by
  classical
  unfold cubeRank
  split
  · let j:Fin p:=Classical.arbitrary _
    have r:=gaussian_radius_strict (d:=p) (fun z=>‖z‖) continuous_norm
      (fun q qp z=>by dsimp only;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg qp])
      (by refine ⟨(fun _=>1),?_⟩;apply norm_pos_iff.mpr;intro zero;have z:=congrFun zero j;norm_num at z)
    simpa only [measureReal_def,pi_norm_le_iff_of_nonempty,Real.norm_eq_abs] using r
  · rename_i hn
    push_neg at hn
    let L:=fun z:Fin n→ℝ=>fun j:Fin p=>(∑i,z i*x i j)/columnNorm x j
    have c:Continuous L:=by dsimp [L];fun_prop
    have sc(q:ℝ)(qp:0≤q)(z:Fin n→ℝ):‖L (q • z)‖=q*‖L z‖:=by
      have e:L (q • z)=q • L z:=by ext j;simp [L,mul_assoc,←Finset.mul_sum,mul_div_assoc]
      rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg qp]
    let j:Fin p:=Classical.arbitrary _
    have nz:∃v:Fin n→ℝ,0<‖L v‖:=by
      let v:=fun i=>x i j
      refine ⟨v,norm_pos_iff.mpr ?_⟩;intro zero
      have h:=congrFun zero j
      change (∑ i,x i j*x i j)/columnNorm x j=0 at h
      have s:∑i,(x i j)^2=0:=by
        have h':∑i,x i j*x i j=0:=(div_eq_zero_iff.mp h).resolve_right (hn j)
        simpa only [pow_two] using h'
      exact hn j (by simp [columnNorm,s])
    have r:=gaussian_radius_strict (d:=n) (fun z=>‖L z‖) c.norm sc nz
    simpa only [measureReal_def,pi_norm_le_iff_of_nonempty,Real.norm_eq_abs,L] using r

/-- Specialization to the fitted centered Gaussian correlation used in Theorem
3.4. Strict change of coordinates needs no nonsingularity assumption. -/
theorem gaussian_prepivot_coverage {n p} [NeZero n] [NeZero p]
    (P:RowLaw p) (a:ℝ) (a0:0<a) (a1:a≤1)
    (R:Rows n p→LocalPair) (bad:Set (Rows n p))
    (fit:∀x∉bad,(R x).valid (fun i:Fin n→Fin n=>empiricalRank (selected x i))
      (fittedCubeCDF x (cubeRank (centered x))) a):
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))
    let H:=fun x=>cubeRank (centered x) (maximum .absolute x)
    let T:=fun x=>(R x).center a
    |coverage P (prepivot (n:=n)) a - a| ≤
      |μ.real {x|H x≤T x}-a| + μ.real bad + μ.real {x | |H x-T x| ≤ (R x).width}:=
  local_coverage_transfer P a a0 a1 (fun x=>cubeRank (centered x)) R bad (fun x _=>cubeRank_strict _) fit

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.gaussian_prepivot_coverage
#print axioms SelfNormalized.EmpiricalPrepivot.cubeRank_strict
