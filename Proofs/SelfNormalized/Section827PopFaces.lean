import SelfNormalized.Section827PopBand
import SelfNormalized.Section827PopRank
import SelfNormalized.Section827PopSqueeze
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p] {T D C H:ℝ} {k:ℕ}
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p}

def lower (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (t:ℝ):RankPlane p→ℂ:=
  boxProfile w χ (inset n (chartWidth d₀ t))
def upper (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (t:ℝ):RankPlane p→ℂ:=
  boxProfile w χ (outset n (chartWidth d₀ t))

theorem test_faces (q:KernelLaw n T w K) (tn:0≤T)
    (tp:0<t) (tu:t<1) (dp:0<D) (hd:d₀∉badScatter P n D)
    (clip:∀v,χ v∈Icc (0:ℝ) 1)
    (hit:∀v,(∀j l,|v (quadraticSlot j l)|<D) → χ v=1 ∧ chartWidth d₀ t v=exactWidth d₀ t v)
    (x:Rows n p):
    let v:=({y:Rows n p|rawRank y≤t}:Set _).indicator (fun _=>(1:ℝ)) x
    let s:=(badScatter P n D).indicator (fun _=>(1:ℝ)) x
    trial (center d₀) (lower w χ d₀ t) x≤v+T/(n:ℝ)^2+s ∧
    v≤trial (center d₀) (upper w χ d₀ t) x+T/(n:ℝ)^2+s:=by
  intro v s
  let z:=point x+center d₀
  have hv:v=(movingCube d₀ t).indicator (fun _=>(1:ℝ)) z:=by
    have h:x∈{y:Rows n p|rawRank y≤t} ↔ z∈movingCube d₀ t:=self_rank x d₀ tp tu
    unfold v
    by_cases b:x∈{y:Rows n p|rawRank y≤t}
    · rw [indicator_of_mem b,indicator_of_mem (h.mp b)]
    rw [indicator_of_not_mem b,indicator_of_not_mem (mt h.mpr b)]
  by_cases bad:x∈badScatter P n D
  · have ss:s=1:=indicator_of_mem bad _
    have a:0≤v:=indicator_nonneg (fun _ _=>zero_le_one) x
    have b:v≤1:=by
      unfold v
      by_cases e:x∈{y:Rows n p|rawRank y≤t}
      · rw [indicator_of_mem e]
      rw [indicator_of_not_mem e];exact zero_le_one
    have u (ψ:ScatterSpace p→NumSpace p):
        trial (center d₀) (boxProfile w χ ψ) x∈Icc (0:ℝ) 1:=by
      rw [trial,box_identity q]
      exact ⟨mul_nonneg (clip z.2).1 (q.box_unit (ψ z.2) z.1).1,
        mul_le_one₀ (clip z.2).2 (q.box_unit _ _).1 (q.box_unit _ _).2⟩
    rw [ss]
    have h:0≤T/(n:ℝ)^2:=div_nonneg tn (sq_nonneg _)
    exact ⟨(u _).2.trans (by linarith),b.trans
      (le_add_of_nonneg_left (add_nonneg (u _).1 h))⟩
  obtain ⟨one,e⟩:=hit z.2 (shift_inside dp hd bad)
  have ss:s=0:=indicator_of_not_mem bad _
  rw [hv,ss,add_zero,add_zero]
  exact box_squeeze q tn (exact_gap d₀ t z (chartWidth d₀ t) e) one

#print axioms test_faces
end SelfNormalized.TwoRunBounds.Pop
end
