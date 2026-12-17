import ThreeDefectTaylor
import PrimitiveTaylor
open Real Set
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

/-- The derivative in direction d can be moved through an arbitrary prefix
of a word whenever the corresponding derivatives are continuous. -/
private theorem prefix_move (d:E)(u v:List E)(f:E→ℝ)
    (sf:ContDiff ℝ (u.length+v.length+1:ℕ) f):
    wordD (d::(u++v)) f=wordD (u++(d::v)) f:=by
  induction u with
  | nil=>rfl
  | cons a u ih=>
    have sg:ContDiff ℝ 2 (wordD (u++v) f):=by
      apply word_smooth
      convert sf using 1 <;> simp only [List.length_append,List.length_cons] <;> congr 1 <;> omega
    have sr:ContDiff ℝ (u.length+v.length+1:ℕ) f:=sf.of_le (by exact_mod_cast (show u.length+v.length+1≤(a::u).length+v.length+1 by simp))
    change ddir d (ddir a (wordD (u++v) f))=ddir a (wordD (u++d::v) f)
    rw [dir_dir_comm d a sg];exact congrArg (ddir a) (ih sr)

def axisWord (a b c:E)(i j k:ℕ):List E:=List.replicate i a++(List.replicate j b++List.replicate k c)
def axisPoint (base a b c:E)(s t u:ℝ):E:=base+s•a+t•b+u•c
def physicalJet (f:E→ℝ)(base a b c:E)(i j k:ℕ)(s t u:ℝ):ℝ:=
  wordD (axisWord a b c i j k) f (axisPoint base a b c s t u)

theorem physical_derivatives {f:E→ℝ}(sf:ContDiff ℝ 10 f)(base a b c:E)(i j k:ℕ)(ijk:i+j+k<10)
    (s t u:ℝ):
    HasDerivAt (fun r=>physicalJet f base a b c i j k r t u) (physicalJet f base a b c (i+1) j k s t u) s ∧
    HasDerivAt (fun r=>physicalJet f base a b c i j k s r u) (physicalJet f base a b c i (j+1) k s t u) t ∧
    HasDerivAt (fun r=>physicalJet f base a b c i j k s t r) (physicalJet f base a b c i j (k+1) s t u) u:=by
  let v:=axisWord a b c i j k
  have ln:v.length=i+(j+k):=by simp [v,axisWord]
  have diff:Differentiable ℝ (wordD v f):=by
    apply ContDiff.differentiable (n:=1) _ (by decide)
    exact word_smooth v (sf.of_le (by exact_mod_cast (show 1+v.length≤10 by omega)))
  have left:HasDerivAt (fun r=>axisPoint base a b c r t u) a s :=by
    simpa [axisPoint] using ((((hasDerivAt_id s).smul_const a).const_add base).add_const (t•b)).add_const (u•c)
  have mid:HasDerivAt (fun r=>axisPoint base a b c s r u) b t :=by
    simpa [axisPoint] using (((hasDerivAt_id t).smul_const b).const_add (base+s•a)).add_const (u•c)
  have right:HasDerivAt (fun r=>axisPoint base a b c s t r) c u :=by
    simpa [axisPoint] using ((hasDerivAt_id u).smul_const c).const_add (base+s•a+t•b)
  have d:=(diff (axisPoint base a b c s t u)).hasFDerivAt
  have bx:wordD (b::v) f=wordD (axisWord a b c i (j+1) k) f:=by
    simpa only [v,axisWord,List.replicate_succ,List.cons_append] using
      prefix_move b (List.replicate i a) (List.replicate j b++List.replicate k c) f (sf.of_le (by simp only [List.length_replicate,List.length_append];exact_mod_cast (show i+(j+k)+1≤10 by omega)))
  have cx:wordD (c::v) f=wordD (axisWord a b c i j (k+1)) f:=by
    simpa only [v,axisWord,List.replicate_succ,List.append_assoc] using
      prefix_move c (List.replicate i a++List.replicate j b) (List.replicate k c) f (sf.of_le (by simp only [List.length_replicate,List.length_append];exact_mod_cast (show i+j+k+1≤10 by omega)))
  constructor
  · have e:=d.comp_hasDerivAt s left
    simpa only [physicalJet,v,axisWord,List.replicate_succ,List.cons_append,wordD,ddir,Function.comp_def] using e
  constructor
  · have e:=d.comp_hasDerivAt t mid
    change HasDerivAt _ (wordD (b::v) f (axisPoint base a b c s t u)) t at e
    rw [bx] at e;exact e
  · have e:=d.comp_hasDerivAt u right
    change HasDerivAt _ (wordD (c::v) f (axisPoint base a b c s t u)) u at e
    rw [cx] at e;exact e

theorem physical_derivative_table {f:E→ℝ}(sf:ContDiff ℝ 10 f)(base a b c:E):
    Differentiates3 (physicalJet f base a b c):=
  ⟨fun i j k d s _ t _ u _=>(physical_derivatives sf base a b c i j k d s t u).1,
   fun i j k d s _ t _ u _=>(physical_derivatives sf base a b c i j k d s t u).2.1,
   fun i j k d s _ t _ u _=>(physical_derivatives sf base a b c i j k d s t u).2.2⟩

theorem curveDerivs (r:ℕ)(F:ℕ→ℝ→ℝ)(d:∀j<r,∀x,HasDerivAt (F j) (F (j+1) x) x):
    iteratedDeriv r (F 0)=F r:=by
  induction r with
  | zero=>simp
  | succ r ih=>
    rw [iteratedDeriv_succ,ih (fun j hj=>d j (by omega))]
    exact funext fun x=>(d r (by omega) x).deriv

theorem physical_333 {f:E→ℝ}(sf:ContDiff ℝ 10 f)(base a b c:E):
    physicalJet f base a b c 3 3 3 0 0 0 =
      CubeDensityChart.thirdMixedJet 3 3 3 (fun s t u=>f (axisPoint base a b c s t u)):=by
  let D:=physicalJet f base a b c
  have z(s t:ℝ): iteratedDeriv 3 (D 0 0 0 s t) 0=D 0 0 3 s t 0:=by
    rw [curveDerivs 3 (fun k=>D 0 0 k s t) (fun k h u=>(physical_derivatives sf base a b c 0 0 k (by omega) s t u).2.2)]
  have y(s:ℝ):iteratedDeriv 3 (fun t=>D 0 0 3 s t 0) 0=D 0 3 3 s 0 0:=by
    rw [curveDerivs 3 (fun j t=>D 0 j 3 s t 0) (fun j h t=>(physical_derivatives sf base a b c 0 j 3 (by omega) s t 0).2.1)]
  have x:iteratedDeriv 3 (fun s=>D 0 3 3 s 0 0) 0=D 3 3 3 0 0 0:=by
    rw [curveDerivs 3 (fun i s=>D i 3 3 s 0 0) (fun i h s=>(physical_derivatives sf base a b c i 3 3 (by omega) s 0 0).1)]
  change _=iteratedDeriv 3 (fun s=>iteratedDeriv 3 (fun t=>iteratedDeriv 3 (D 0 0 0 s t) 0) 0) 0
  simp_rw [z,y,x];rfl

theorem physical_three_taylor_zero {f:E→ℝ}(sf:ContDiff ℝ 10 f)(base a b c:E){H:ℝ}(hp:0≤H)
    (bound:∀s∈RowBox,∀t∈RowBox,∀u∈RowBox,‖iteratedFDeriv ℝ 10 f (axisPoint base a b c s t u)‖≤H)
    (atZero:physicalJet f base a b c 3 3 3 0 0 0=0):
    |threeRem (physicalJet f base a b c)| ≤ H*‖a‖^4*‖b‖^3*‖c‖^3+
       H*‖a‖^3*‖b‖^4*‖c‖^3+H*‖a‖^3*‖b‖^3*‖c‖^4:=by
  have all(i j k:ℕ)(ijk:i+j+k=10)(s:ℝ)(hs:s∈RowBox)(t:ℝ)(ht:t∈RowBox)(u:ℝ)(hu:u∈RowBox):
      |physicalJet f base a b c i j k s t u|≤H*‖a‖^i*‖b‖^j*‖c‖^k:=by
    let w:=axisWord a b c i j k
    have ln:w.length=10:=by simp [w,axisWord];omega
    have v:=word_bound w (by rw [ln];exact sf) (axisPoint base a b c s t u) (H:=H) (by rw [ln];exact bound s hs t ht u hu)
    simpa [physicalJet,w,axisWord,normWord,mul_assoc] using v
  exact three_defect_taylor _ (physical_derivative_table sf base a b c) atZero (by positivity) (by positivity) (by positivity)
    (all 4 3 3 (by decide)) (all 3 4 3 (by decide)) (all 3 3 4 (by decide))

theorem physical_three_taylor {f:E→ℝ}(sf:ContDiff ℝ 10 f)(base a b c:E){H:ℝ}(hp:0≤H)
    (bound:∀s∈RowBox,∀t∈RowBox,∀u∈RowBox,‖iteratedFDeriv ℝ 10 f (axisPoint base a b c s t u)‖≤H)
    (reflection:∀s t u,f (axisPoint base a b c s t u)=f (axisPoint base a b c (-s) (-t) (-u))):
    |threeRem (physicalJet f base a b c)| ≤ H*‖a‖^4*‖b‖^3*‖c‖^3+
       H*‖a‖^3*‖b‖^4*‖c‖^3+H*‖a‖^3*‖b‖^3*‖c‖^4:=by
  exact physical_three_taylor_zero sf base a b c hp bound ((physical_333 sf base a b c).trans
    (CubeDensityChart.third_odd_jet 3 3 3 _ reflection (by decide)))

end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.physical_three_taylor
