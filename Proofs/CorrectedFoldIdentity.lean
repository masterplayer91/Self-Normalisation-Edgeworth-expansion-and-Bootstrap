import CorrectedPhysicalMoments
open MeasureTheory Finset Set Real
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification GrowingGaussian EmpiricalGaussian OrdinaryCLT SampleMarks
variable {Ω:Type*}[MeasurableSpace Ω]

theorem fold_face_exact {p m l:ℕ}(X:Ω→Vec p)(x:Fin m→Ω)(y:Fin l→Ω)(a h:ℝ)(nh:h^2*((m:ℝ)+l)=1):
    let z:Rows (m+l) p:=fun i=>X (glue m l (x,y) i)
    foldFace false X a h x y=rawFaceRows z a h:=by
  intro z
  have nn:((m+l:ℕ):ℝ)≠0:=by rw [Nat.cast_add];intro n;rw [n,mul_zero] at nh;norm_num at nh
  have h2:h^2=((m+l:ℕ):ℝ)⁻¹:=by rw [←one_div,eq_div_iff nn];simpa only [Nat.cast_add] using nh
  have sf(f:Ω→ℝ):(∑i,f (x i))+(∑i,f (y i))=∑i,f (glue m l (x,y) i):=(sum_glue (m:=m) (k:=l) (x,y) f).symm
  rw [actual_raw_state]
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · funext i j
        have d:=sf (fun w=>X w i*X w j)
        change h^2*_=(∑k,z k i*z k j)/_
        rw [d,h2];ring
      · rfl
    · funext i j k
      have d:=sf (fun w=>X w i*X w j*X w k)
      change h^3*_=h*((∑b,z b i*z b j*z b k)/_)
      rw [d,show h^3=h*h^2 by ring,h2];ring
  · apply Prod.ext
    · funext i
      have d:=sf (fun w=>X w i)
      change h^2*_=(∑b,z b i)/_
      rw [d,h2];ring
    · rfl

/-- Exact coefficient-bearing cutoff for the actual untruncated observed
two-fold row array. The same identity applies to an outer rematched array. -/
theorem corrected_fold_cutoff {p m l:ℕ}[NeZero (m+l)](X:Ω→Vec p)(x:Fin m→Ω)(y:Fin l→Ω)(a h:ℝ)
    (nh:h^2*((m:ℝ)+l)=1)(b:Bool)(j:Fin p):
    let z:Rows (m+l) p:=fun i=>X (glue m l (x,y) i)
    let P:=standardizedFitted z (varianceScale z)
    (∀i,0 < inSample z i i) →
    correctedFace b j (foldFace false X a h x y)=sqrt (m2 z j j)*
      (upperScatterRadius (correl P,a)+(if b then doubleCubic else quantCubic) ((correl P,a),h • parentThird P)):=by
  intro z P vp
  rw [fold_face_exact X x y a h nh];exact corrected_data_face z a h vp b j
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.corrected_fold_cutoff
