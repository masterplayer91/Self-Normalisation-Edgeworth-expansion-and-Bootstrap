import SelfNormalized.Section827PopMixShift
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

open Filter
open scoped Topology

variable [NeZero p] {d₀ x:Rows n p} {D:ℝ} {χ:ScatterSpace p→ℝ} {w:NumSpace p→ℂ}

def shift (d₀ x:Rows n p):ScatterSpace p:=(point x).2-(point d₀).2

theorem chart_shift (d₀ x:Rows n p) (a:ℝ) (v:ScatterSpace p):
    chartWidth d₀ a (v+shift d₀ x)=chartWidth x a v:=by
  have h:(scatterEntry (normalizedRows d₀),a)+slotMap p (v+shift d₀ x)=
      (scatterEntry (normalizedRows x),a)+slotMap p v:=by
    apply Prod.ext
    · funext i j
      change scatterEntry (normalizedRows d₀) i j+(v+shift d₀ x) (quadraticSlot i j)=
        scatterEntry (normalizedRows x) i j+v (quadraticSlot i j)
      rw [Pi.add_apply,shift,Pi.sub_apply,point_scatter,point_scatter]
      ring
    rfl
  funext i
  rw [chartWidth,h];rfl

theorem near_zero (dp:0<D) (hd:d₀∉badScatter P n D) (hx:x∉badScatter P n D)
    (unit:∀v,(∀i j,|v (quadraticSlot i j)|<D) → χ v=1) (a:ℝ) (s:NumSpace p):
    (fun v=>shiftScatter (shift d₀ x) (boxProfile w χ (chartWidth d₀ a)) (s,v)) =ᶠ[𝓝 0]
      (fun v=>boxProfile w χ (chartWidth x a) (s,v)):=by
  have loc (b:ScatterSpace p) (hb:∀i j,|b (quadraticSlot i j)|<D):
      ∀ᶠ v:ScatterSpace p in 𝓝 0,χ (v+b)=1:=by
    have ev (i j:Fin p):∀ᶠ v:ScatterSpace p in 𝓝 0,|(v+b) (quadraticSlot i j)|<D:=by
      have c:Continuous (fun v:ScatterSpace p=>|(v+b) (quadraticSlot i j)|):=by fun_prop
      exact (c.tendsto 0).eventually (gt_mem_nhds (by simpa using hb i j))
    exact (eventually_all.mpr (fun i=>eventually_all.mpr (ev i))).mono (fun v hv=>unit _ hv)
  have e:∀i j,|shift d₀ x (quadraticSlot i j)|<D:=by
    intro i j
    simpa [shift,center,sub_eq_add_neg] using shift_inside dp hd hx i j
  filter_upwards [loc (shift d₀ x) e,loc 0 (fun _ _=>by simpa using dp)] with v h g
  rw [add_zero] at g
  simp only [shiftScatter,boxProfile,chart_shift,h,g]

#print axioms near_zero
end SelfNormalized.TwoRunBounds.Pop
end
