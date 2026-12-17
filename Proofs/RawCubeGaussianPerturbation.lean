import RawCubeFiniteBandFaces
import DeepCoupling

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
set_option maxHeartbeats 1000000
namespace SelfNormalized.EmpiricalPrepivot
open EmpiricalOrdinary EmpiricalOrdinary.AnyBand Specification PositiveScalar

/-- A face whose value increases by exactly one in direction v has a
Lipschitz cdf if probabilities of all translates are Lipschitz. This
applies to an arbitrary measurable scatter dependency orthogonal to v. -/
theorem transversal_face_cdf {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    [MeasurableSpace E] (P:Measure E)
    {C:ℝ}(c0:0≤C)(regular:∀A:Set E,MeasurableSet A→∀v w:E,
      |P.real {x|v+x∈A}-P.real {x|w+x∈A}|≤C*‖v-w‖)
    (Y:E→ℝ)(my:Measurable Y)(v:E)(vn:‖v‖≤1)
    (trans:∀s x,Y (s • v+x)=s+Y x) (a b:ℝ) :
    |P.real {x|Y x≤a}-P.real {x|Y x≤b}|≤C*|a-b| := by
  let A:={x:E|Y x≤0}
  have eqn(r:ℝ):{x:E|(-r) • v+x∈A}={x|Y x≤r}:=by
    ext x;change Y ((-r) • v+x)≤0 ↔ Y x≤r;rw [trans];constructor <;>intro h <;>linarith
  have q:=regular A (measurableSet_le my measurable_const) ((-a) • v) ((-b) • v)
  rw [eqn,eqn,←sub_smul,norm_smul,Real.norm_eq_abs,show -a - -b= -(a-b) by ring,abs_neg] at q
  exact q.trans (mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_left vn (abs_nonneg (a-b))) c0)

private theorem measurable_face (t:ℝ)(s:Bool):Measurable (fun w:ℝ×ℝ=>cubeFace t w.1 w.2 s):=by
  cases s <;> simp only [cubeFace,Bool.false_eq_true,↓reduceIte] <;> fun_prop

/-- Remove an actual Gaussian perturbation from every raw cube for an
arbitrary parent P. Only the smoothed law must have a translation bound.
The direction v_j changes the jth numerator and fixes its scatter. -/
theorem coupled_lifted_cube {p k:ℕ}[NeZero k] (P:Measure (EV k))[IsProbabilityMeasure P]
    (n l:ℕ)(np:0<n){σ C:ℝ}(sp:0<σ)(cp:0≤C)
    (reg:∀A:Set (EV k),MeasurableSet A→∀v w:EV k,
     |(noised P σ).real {x|v+x∈A}-(noised P σ).real {x|w+x∈A}|≤C*‖v-w‖)
    (u s:Fin p→EV k→L[ℝ]ℝ)(a b:Vec p)(t:ℝ)(v:Fin p→EV k)
    (un:∀j,‖u j‖≤1)(sn:∀j,‖s j‖≤1)(vn:∀j,‖v j‖≤1)
    (uv:∀j,u j (v j)=1)(sv:∀j,s j (v j)=0):
    let A:={x:EV k|liftedCube t (fun j=>a j+u j x) (fun j=>b j+s j x)}
    let d:=σ*n
    |P.real A-(noised P σ).real A|≤
      (∫z:EV k,‖z‖^l ∂gaussianVec k)/(n:ℝ)^l+(p:ℝ)*2*(3*C*(d+|t| *sqrt d)) := by
  intro A d
  let ν:=P.prod (gaussianVec k)
  let X:EV k×EV k→EV k:=Prod.fst
  let Y:=fun z:EV k×EV k=>z.1+σ • z.2
  have xm:Measurable X:=measurable_fst
  have ym:Measurable Y:=by dsimp [Y];fun_prop
  have mx:MeasurePreserving X ν P:=⟨xm,by simp [X,ν]⟩
  have my:MeasurePreserving Y ν (noised P σ):=⟨ym,rfl⟩
  have A_m:MeasurableSet A:=by
    dsimp only [A,liftedCube]
    rw [setOf_forall];apply MeasurableSet.iInter;intro j;rw [setOf_forall];apply MeasurableSet.iInter;intro f
    exact measurableSet_le ((measurable_face t f).comp ((measurable_const.add (u j).continuous.measurable).prodMk
      (measurable_const.add (s j).continuous.measurable))) measurable_const
  let bad:={z:EV k×EV k|(n:ℝ)<‖z.2‖}
  let Z:EV k×EV k→EV k:=Prod.snd
  have mz:MeasurePreserving Z ν (gaussianVec k):=⟨measurable_snd,by simp [Z,ν]⟩
  have badbd:ν.real bad≤(∫z:EV k,‖z‖^l ∂gaussianVec k)/(n:ℝ)^l:=
    (mz.measureReal_preimage (measurableSet_lt measurable_const measurable_id.norm).nullMeasurableSet).trans_le
      (gaussian_cut_tail k l n np)
  have dpos:0<d:=by dsimp [d];positivity
  have Dpos:0<d+|t| *sqrt d:=lt_of_lt_of_le dpos (le_add_of_nonneg_right (by positivity))
  have close (z:EV k×EV k)(safe:z∉bad)(U:EV k→L[ℝ]ℝ)(un:‖U‖≤1)(a₀:ℝ):
      |(a₀+U (X z))-(a₀+U (Y z))|≤d:=by
    have nbound:‖z.2‖≤n:=le_of_not_gt safe
    have e: (a₀+U (X z))-(a₀+U (Y z))= -(σ*U z.2):=by simp only [X,Y,map_add,map_smul,smul_eq_mul];ring
    rw [e,abs_neg,abs_mul,abs_of_pos sp]
    change σ*|U z.2|≤σ*n
    apply mul_le_mul_of_nonneg_left _ sp.le
    exact (U.le_opNorm _).trans ((mul_le_mul_of_nonneg_right un (norm_nonneg _)).trans (by simpa using nbound))
  have shell(j:Fin p)(f:Bool):
      ν.real {z| |cubeFace t (a j+u j (Y z)) (b j+s j (Y z)) f|≤d+|t| *sqrt d}≤3*C*(d+|t| *sqrt d):=by
    let F:=fun x:EV k=>cubeFace t (a j+u j x) (b j+s j x) f
    have mf:Measurable F:=(measurable_face t f).comp ((measurable_const.add (u j).continuous.measurable).prodMk (measurable_const.add (s j).continuous.measurable))
    let v':=if f then v j else -(v j)
    have vnorm:‖v'‖≤1:=by cases f <;>simpa [v'] using vn j
    have trans(c:ℝ)(x:EV k):F (c • v'+x)=c+F x:=by
      cases f <;>simp [F,v',cubeFace,uv,sv] <;>ring
    haveI : IsProbabilityMeasure (noised P σ):=isProbabilityMeasure_map ym.aemeasurable
    have bd:=face_shell_from_lipschitz (noised P σ) F mf Dpos (transversal_face_cdf _ cp reg F mf v' vnorm trans)
    exact (my.measureReal_preimage (measurableSet_le mf.abs measurable_const).nullMeasurableSet).trans_le bd
  have K:=raw_cube_coupling ν (fun z j=>a j+u j (X z)) (fun z j=>b j+s j (X z))
    (fun z j=>a j+u j (Y z)) (fun z j=>b j+s j (Y z)) t bad dpos.le
    (fun z sz j=>⟨close z sz _ (un j) _,close z sz _ (sn j) _⟩) shell
  rw [←mx.measureReal_preimage A_m.nullMeasurableSet,←my.measureReal_preimage A_m.nullMeasurableSet]
  exact K.trans (add_le_add_right badbd _)
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.coupled_lifted_cube
