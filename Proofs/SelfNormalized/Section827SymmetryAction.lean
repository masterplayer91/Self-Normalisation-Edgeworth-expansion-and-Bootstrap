import SelfNormalized.Section827SymmetryMoments
import SelfNormalized.Section827JetLayers
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

variable {f:RankPlane p→ℂ} {s:NumSpace p}

def SliceValue (g y:ScatterSpace p→ℂ) (v:ℂ):Prop:=
  Integrable (fun t=>g t*y t) volume ∧ (∫t,g t*y t)=v

namespace SliceValue
variable {g y z:ScatterSpace p→ℂ} {u v:ℂ}

theorem add (h:SliceValue g y u) (h':SliceValue g z v):
    SliceValue g (fun t=>y t+z t) (u+v):=by
  simp only [SliceValue,mul_add]
  exact ⟨h.1.add h'.1,by rw [integral_add h.1 h'.1,h.2,h'.2]⟩

theorem scale (h:SliceValue g y u) (c:ℂ):
    SliceValue g (fun t=>y t*c) (u*c):=by
  simp only [SliceValue,←mul_assoc]
  exact ⟨h.1.mul_const _,by rw [integral_mul_const,h.2]⟩

theorem congr (h:SliceValue g y u) (eq:∀t,y t=z t) (e:u=v):
    SliceValue g z v:=by
  rwa [←funext eq,←e]

theorem sum {ι:Type*} {Y:ι→ScatterSpace p→ℂ} {V:ι→ℂ} (D:Finset ι)
    (h:∀i∈D,SliceValue g (Y i) (V i)):
    SliceValue g (fun t=>∑i∈D,Y i t) (∑i∈D,V i):=by
  simp only [SliceValue,Finset.mul_sum]
  exact ⟨integrable_finset_sum _ (fun i hi=>(h i hi).1),
    (integral_finset_sum _ (fun i hi=>(h i hi).1)).trans
      (Finset.sum_congr rfl fun i hi=>(h i hi).2)⟩

end SliceValue

end SelfNormalized.TwoRunBounds
end
