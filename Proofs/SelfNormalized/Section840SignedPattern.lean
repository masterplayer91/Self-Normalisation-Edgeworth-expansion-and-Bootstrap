import SelfNormalized.Section840SignedTrial
import SelfNormalized.Section840Noise
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open TwoSided Motion
open Calibration.Endpoints.Strip (projectedGap)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 5500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S:ℝ}



open Section811 Calibration.Base
open WildOrthantGeometry (orthant)
open Calibration.Endpoints.Strip (tangentRetained adjusted tangentHalf tangentValue)

def observed (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k↪Fin p) (h:Vec p→ℝ) (H T s:ℝ) :=
 (sample P n).real (retainAll n J h H T ∩ {x|∀j,s<movingEvent J s h x j})

theorem one_bracket (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k↪Fin p)
    (hm:Measurable h) (H T s:ℝ) {v:ℝ≥0} (vp:v≠0) {d:ℝ} (dn:0≤d) :
    retainedPlus n P J h H T s v (flatCut (s+d)) - noiseCost k v d ≤
      observed n P J h H T s ∧
    observed n P J h H T s ≤ retainedPlus n P J h H T s v (flatCut (s-d)) + noiseCost k v d := by
  have b:=blur_sandwich (sample P n) (retainAll n J h H T) (movingEvent J s h) vp dn s
  unfold retainedPlus
  rw [blur_eq _ (retain_meas n J hm H T) (movingEvent_meas n J s hm) vp,
      blur_eq _ (retain_meas n J hm H T) (movingEvent_meas n J s hm) vp]
  refine ⟨b.1,le_trans ?_ b.2⟩
  exact measureReal_mono (fun _ hx=>⟨hx.1,fun j=>(hx.2 j).le⟩)


/-- The trial with positive sign has exactly the original deterministic
    quadratic displacement, including the empirical centering. -/
theorem moving_eq_adjusted (n:ℕ) [NeZero n] (J:Fin k↪Fin p) (h:Vec p→ℝ)
    (s:ℝ) (x:Rows n p) (j:Fin k):
    movingEvent J s h x j=adjusted n (s/(2*√n)) (J j) h x:=by
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  have coef:(s/(2*√n))/√n=(s/2)/(n:ℝ):=by
    rw [div_div,div_div,mul_assoc,←sq,sq_sqrt np.le]
  have one:tangentHalf n (s/(2*√n)) (J j) x=(∑i,x i (J j))/√n-
      s/2*((∑i,((x i (J j))^2-1))/n):=by
    dsimp only [tangentHalf,tangentValue]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,sub_div]
    have sc:=congrArg (fun t:ℝ=>t*(∑i,((x i (J j))^2-1))) coef
    apply congrArg (fun t:ℝ=>(∑i,x i (J j))/√n-t)
    convert sc using 1 <;> ring
  simp only [movingEvent,trial,motion,Motion.offset,coordinateEmpiricalSquare,
     adjusted,one,Moving.shift,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
     nsmul_eq_mul,mul_one,sub_div,div_self np.ne']
  ring

theorem ceiling_test (n:ℕ) (p:ℕ) [NeZero n] [NeZero p] {r:ℝ} (rp:0<r) (y:ℝ):
    y^2≤r^2*(n:ℝ)^2/(logSize n p)^3 ↔ |y|≤ceiling n p r:=by
  have dp:0<logSize n p:=zero_lt_one.trans_le (logSize_ge_one n p)
  have qn:0≤ceiling n p r:=by unfold ceiling;positivity
  have eq:ceiling n p r^2 = r^2*(n:ℝ)^2/(logSize n p)^3:=by
    unfold ceiling
    rw [div_pow,mul_pow,mul_pow,sq_sqrt dp.le]
    ring
  rw [← eq,←sq_le_sq₀ (abs_nonneg y) qn,sq_abs]

/-- Identification before Fourier inversion. Nonempty intersections
    ensure that the common row condition is actually enforced. -/
theorem observed_pattern (n:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (J:Fin k↪Fin p) (h:Vec p→ℝ) (s:ℝ) {r:ℝ} (rp:0<r)
    {I:Finset (Fin p)} (ne:I.Nonempty) (enum:∀j,j∈I ↔ ∃i,J i=j) :
    (sample P n).real {x|I⊆tangentRetained h r s x} =
      observed n P J h (height n p r) (ceiling n p r) s:=by
  unfold observed
  congr 1
  ext x
  simp only [Set.mem_inter_iff,Set.mem_setOf_eq]
  constructor
  · intro hit
    have ok(j:Fin k):= (mem_filter.mp (hit ((enum _).mpr ⟨j,rfl⟩))).2
    constructor
    · intro i
      obtain ⟨u,hu⟩:=ne
      obtain ⟨a,ha⟩:=(enum u).mp hu
      exact ⟨(ceiling_test n p rp _).mp ((ok a).2 i).1,fun j=>((ok j).2 i).2⟩
    · intro j
      rw [moving_eq_adjusted]
      exact (ok j).1
  · rintro ⟨good,d⟩ j hj
    obtain ⟨l,rfl⟩:=(enum j).mp hj
    refine mem_filter.mpr ⟨Finset.mem_univ _,?_,fun i=>?_⟩
    · rw [←moving_eq_adjusted]
      exact d l
    · exact ⟨(ceiling_test n p rp _).mpr (good i).1,(good i).2 l⟩

#print axioms one_bracket
#print axioms observed_pattern
end OrdinaryWildThreeHalves.EvenFit.Signed
