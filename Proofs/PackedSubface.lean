import PackedQuarticRows
import UniformPositiveFit
open MeasureTheory Real Set Finset
open scoped BigOperators ContDiff
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalOrdinary.AnyBand EmpiricalReservoir BootstrapInterpolation
open PolynomialBandShift (Frame)
def orientation (v:Fin 3):ℝ:=if v=1 then 1 else -1
def faceCoordinates {p k}(F:Frame p k 4)(x:EV k):Vec p:=fun j=>x (packedLin F j)
abbrev ActiveSide {p}(s:Fin p→Fin 3):= {i:Fin p // s i≠0}
def faceIndex {p}(s:Fin p→Fin 3):Fin (Fintype.card (ActiveSide s))≃ActiveSide s:=(Fintype.equivFin _).symm
def orientProj {p k}(F:Frame p k 4)(s:Fin p→Fin 3)(j:Fin (Fintype.card (ActiveSide s))):EV k→L[ℝ]ℝ:=
  let i:Fin p:=faceIndex s j
  orientation (s i) • EuclideanSpace.proj (𝕜:=ℝ) (packedLin F i)
def orientVector {p k}(F:Frame p k 4)(s:Fin p→Fin 3)(j:Fin (Fintype.card (ActiveSide s))):EV k:=
  let i:Fin p:=faceIndex s j
  EuclideanSpace.single (packedLin F i) (orientation (s i))

theorem orient_proj_norm {p k}(F:Frame p k 4)(s:Fin p→Fin 3)(j:Fin (Fintype.card (ActiveSide s))):
   ‖orientProj F s j‖≤1 ∧ ‖orientVector F s j‖≤1 ∧ orientProj F s j (orientVector F s j)=1:=by
  let i:Fin p:=faceIndex s j
  have unit:|orientation (s i)|=1:=by unfold orientation;split <;> norm_num
  have pr:‖EuclideanSpace.proj (𝕜:=ℝ) (packedLin F i)‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one;intro x
    exact (PiLp.norm_apply_le x (packedLin F i)).trans_eq (one_mul _).symm
  constructor
  · change ‖orientation (s i) • EuclideanSpace.proj (𝕜:=ℝ) (packedLin F i)‖≤1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one;intro x
    change |orientation (s i)*x (packedLin F i)|≤1*‖x‖
    rw [abs_mul,unit,one_mul,one_mul];exact PiLp.norm_apply_le x (packedLin F i)
  constructor
  · change ‖EuclideanSpace.single (packedLin F i) (orientation (s i))‖≤1
    simpa [Real.norm_eq_abs,unit] using (le_refl (1:ℝ))
  · change orientation (s i)*(EuclideanSpace.single (packedLin F i) (orientation (s i))) (packedLin F i)=1
    rw [EuclideanSpace.single_apply];simp [orientation];split <;> norm_num

def packedDisplacement {p k}(F:Frame p k 4)(s:Fin p→Fin 3)(w:Vec p):EV k:=
  toEucl (fun j=>∑i:Fin p,if packedLin F i=j then orientation (s i)*(w i-1) else 0)

theorem displacement_eq {p k}(F:Frame p k 4)(s:Fin p→Fin 3)(w:Vec p)(j:Fin p):
    packedDisplacement F s w (packedLin F j)=orientation (s j)*(w j-1):=by
  classical
  change (∑i:Fin p,if packedLin F i=packedLin F j then _ else 0)=_
  simp [(packed_injective F).eq_iff]

theorem packed_linear_degree {p k}(F:Frame p k 4)(j:Fin p):PolynomialBandShift.deg (F.ex (packedLin F j))=1:=by
  unfold packedLin;rw [packed_slot_eq,degree_slots]
def packedFrozen {k N}(d:Fin k→ℕ){h δ:ℝ}(hp:0≤h)(h1:h≤1)(hd:h/2≤δ):
    OperatorFrozenFit (EV k) k N (qsmallLoad d h) δ where
  u:=fun _=>1
  a:=0
  T:=qlow d
  A:=qA d h
  e:=h/2
  tp:=(row_load_norm d hp h1).1
  aa:=qA_norm d hp h1
  ep:=by rw [abs_of_nonneg (by positivity:0≤h/2)];exact hd
  es:=by rw [abs_of_nonneg (by positivity:0≤h/2)];linarith only [h1]
  ax:=qA_axis d h
/-- Exact geometric bridge for any translated physical state, including points
outside the central class where the globally continued width is evaluated. -/
theorem packed_region {p k}(F:Frame p k 4)(s:Fin p→Fin 3)(w:EV k→Vec p){h δ:ℝ}
    (hp:0≤h)(h1:h≤1)(hd:h/2≤δ)(x z:EV k):
    let d:=fun i=>PolynomialBandShift.deg (F.ex i)
    let face:=cubePiece (faceCoordinates F) (fun t=>w (qfitLoad d h t)) s
    x+qrowLoad d h z∈face ↔ z∈(packedFrozen d hp h1 hd).region
      (fun v=>packedDisplacement F s (w ((2:ℝ) • v))) (orientProj F s) x:=by
  intro d face
  let v:=x+qrowLoad d h z
  have co(i:Fin p):v (packedLin F i)=z (packedLin F i)+x (packedLin F i):=by
    change x _+h^(d _-1)*z _=_
    rw [show d (packedLin F i)=1 from packed_linear_degree F i];ring
  have cr(i:Fin p):(z+qlow d x) (packedLin F i)=v (packedLin F i):=by
    change z _+(if d _=1 then 1 else 0)*x _=_
    rw [show d (packedLin F i)=1 from packed_linear_degree F i,if_pos rfl,one_mul,co]
  let W:=w (qfitLoad d h v)
  have eq(j:Fin (Fintype.card (ActiveSide s))):
      orientProj F s j ((z+qlow d x)-packedDisplacement F s (w ((2:ℝ) • (0+qA d h (z+qlow d x,x)))))≤1 ↔
        sideInequality (s (faceIndex s j)) (v (packedLin F (faceIndex s j))) (W (faceIndex s j)):=by
    let i:Fin p:=faceIndex s j
    rw [zero_add,qA_action d (degree_pos_frame F)]
    change orientation (s i)*((z+qlow d x) (packedLin F i)-packedDisplacement F s W (packedLin F i))≤1 ↔ sideInequality (s i) _ _
    rw [displacement_eq,cr]
    have nz:s i≠0:=(faceIndex s j).property
    unfold orientation sideInequality;rw [if_neg nz];split <;> simp <;> constructor <;> intro a <;> linarith only [a]
  change (∀i,sideInequality (s i) (v (packedLin F i)) (W i)) ↔
    ∀j,orientProj F s j ((z+qlow d x)-packedDisplacement F s (w ((2:ℝ) • (0+qA d h (z+qlow d x,x)))))≤1
  constructor
  · intro a j;exact (eq j).mpr (a _)
  · intro b i;by_cases yes:s i=0
    · simp [sideInequality,yes]
    · let j:Fin (Fintype.card (ActiveSide s)):=(faceIndex s).symm ⟨i,yes⟩
      have val:faceIndex s j=(⟨i,yes⟩:ActiveSide s):=(faceIndex s).apply_symm_apply _
      have res:=(eq j).mp (b j)
      change sideInequality (s (faceIndex s j)) (v (packedLin F (faceIndex s j))) (W (faceIndex s j)) at res
      rw [val] at res;exact res
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.packed_region
