import CorrectedFaceMarks
open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification EmpiricalCube
variable {p:ℕ}{Ω:Type*}[MeasurableSpace Ω]
def fixedFace (p:ℕ)(a h:ℝ):Whole p:=(((0,a),0),(0,h))
def populationFace (μ:Measure Ω)(X:Ω→Vec p)(a h:ℝ):Whole p:=fixedFace p a h+faceLoad (meanFaceCell μ X h)
def foldFace {m l:ℕ}(c:Bool)(X:Ω→Vec p)(a h:ℝ)(x:Fin m→Ω)(y:Fin l→Ω):Whole p:=
    fixedFace p a h+faceLoad (h^2 • ((∑i,faceCell c h (X (x i)))+∑i,faceCell c h (X (y i))))

theorem actual_capped_state {m l:ℕ}(μ:Measure Ω)(X:Ω→Vec p)(a h:ℝ)(x:Fin m→Ω)(y:Fin l→Ω)
    (nh:h^2*((m:ℝ)+l)=1):
    populationFace μ X a h+faceLoad (blockMark h (centeredFaceCell μ X h) x+blockMark h (centeredFaceCell μ X h) y)=foldFace true X a h x y:=by
  unfold populationFace foldFace
  rw [add_assoc,←map_add];congr 2
  ext j
  have id:h^2*((m:ℝ)+l)*meanFaceCell μ X h j=meanFaceCell μ X h j:=by rw [nh,one_mul]
  simp only [Pi.add_apply,blockMark,centeredFaceCell,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,smul_eq_mul];linarith only [id]

theorem actual_raw_state {m l:ℕ}(X:Ω→Vec p)(a h:ℝ)(x:Fin m→Ω)(y:Fin l→Ω):
    foldFace false X a h x y=(((fun i j=>h^2*((∑k,X (x k) i*X (x k) j)+∑k,X (y k) i*X (y k) j),a),
      fun i j k=>h^3*((∑v,X (x v) i*X (x v) j*X (x v) k)+∑v,X (y v) i*X (y v) j*X (y v) k)),
      (fun i=>h^2*((∑k,X (x k) i)+∑k,X (y k) i),h)):=by
  ext <;>simp [foldFace,fixedFace,faceLoad,faceCell,Finset.sum_apply,mul_assoc,←mul_sum] <;>ring

def oversize {n:ℕ}(X:Ω→Vec p)(h:ℝ):Set (Fin n→Ω):={x|∃i,1<h*‖X (x i)‖}
theorem oversize_meas {n:ℕ}(X:Ω→Vec p)(xm:Measurable X)(h:ℝ):MeasurableSet (oversize (n:=n) X h):=by
  unfold oversize;rw [setOf_exists];apply MeasurableSet.iUnion;intro j;apply measurableSet_lt measurable_const;fun_prop

theorem oversize_fourth {n:ℕ}(μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(xm:Measurable X)
    (mom:Integrable (fun x=>‖X x‖^4) μ){h:ℝ}(hp:0≤h):
    (Measure.pi (fun _:Fin n=>μ)).real (oversize X h)≤(n:ℝ)*h^4*(∫x,‖X x‖^4 ∂μ):=by
  let B:={x:Ω|1<h*‖X x‖}
  have bm:MeasurableSet B:=measurableSet_lt measurable_const (measurable_const.mul xm.norm)
  have subs:B⊆{x:Ω|1≤h^4*‖X x‖^4}:=by
    intro x hx;change (1:ℝ)<h*‖X x‖ at hx
    change (1:ℝ)≤_;rw [←mul_pow];exact one_le_pow₀ hx.le
  have mb:μ.real B≤h^4*(∫x,‖X x‖^4 ∂μ):=by
    have mk:=mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (fun x=>show 0≤h^4*‖X x‖^4 by positivity)) (mom.const_mul (h^4)) (1:ℝ)
    rw [one_mul,integral_const_mul] at mk;exact (measureReal_mono subs).trans mk
  have fold:oversize (n:=n) X h=⋃i:Fin n,(fun x:Fin n→Ω=>x i) ⁻¹' B:=by ext x;simp [oversize,B]
  rw [fold];apply (measureReal_iUnion_fintype_le _).trans
  have eqn(i:Fin n):(Measure.pi (fun _:Fin n=>μ)).real ((fun x:Fin n→Ω=>x i) ⁻¹' B)=μ.real B:=
    (EmpiricalMoments.projection_preserves μ i).measureReal_preimage bm.nullMeasurableSet
  simp_rw [eqn];simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left mb (by positivity)

theorem capped_is_raw {m l:ℕ}(X:Ω→Vec p)(a h:ℝ)(x:Fin m→Ω)(y:Fin l→Ω)(hx:x∉oversize X h)(hy:y∉oversize X h):
    foldFace true X a h x y=foldFace false X a h x y:=by
  have same(v:Ω)(b:h*‖X v‖≤1):faceCell true h (X v)=faceCell false h (X v):=by
    funext i;unfold faceCell;split <;> simp [not_lt.mpr b]
  have l(i):faceCell true h (X (x i))=faceCell false h (X (x i)):=same _ (le_of_not_gt (fun w=>hx ⟨i,w⟩))
  have r(i):faceCell true h (X (y i))=faceCell false h (X (y i)):=same _ (le_of_not_gt (fun w=>hy ⟨i,w⟩))
  unfold foldFace;simp_rw [l,r]
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.actual_raw_state
