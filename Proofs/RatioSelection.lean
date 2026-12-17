import UniformProjection
import PhysicalSelection
import ConcreteCap
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators
namespace SelfNormalized.CutProjection
open SelfNormalized.Specification SelfNormalized.ProjectionDisk SelfNormalized.Experiments
open SelfNormalized.EndpointVariance SelfNormalized.RowCoefficient SelfNormalized.GaussianSymbols
open SelfNormalized.OperatorCylinder SelfNormalized.ProjectedSandwich SelfNormalized.ShiftedInversion
open SelfNormalized.PopulationAssembly SelfNormalized.CapFourier SelfNormalized.WildFourier

theorem load_selected_N {k p} (e:Fin k↪Fin p) (sg:Vec k) (h:ℝ):
    loadingN e sg h=selectedLoad e (fun j=>h*sg j):= by
  funext i j;simp [loadingN,coordinateLoad,selectedLoad,eq_comm,mul_comm]
theorem load_selected_Q {k p} (e:Fin k↪Fin p) (h:ℝ):
    loadingS e h=selectedLoad e (fun _=>h^2):=by
  funext i j;simp [loadingS,coordinateLoad,selectedLoad,eq_comm]

theorem loaded_sample_cap {k p n} (I:Finset (Fin p)) (B Q:Fin k→Fin p→ℝ) (t:Vec k) (τ b:ℝ)
    (χ:ℝ→ℝ) (x:Rows n p) (i:Fin k):
    sampleCap I B (affineLoads Q t) Q t τ b χ x i =
      loadedNum I B τ i x-t i*((loadedSc I Q τ i x)/2+
         χ ((loadedSc I Q τ i x)/b)*root0 (loadedSc I Q τ i x)) :=by
  have lin (u v:Vec p) (y:Vec p):cutPhase I τ u v y=realLinear I u τ y+realSquares I v τ y := by
    simp [cutPhase,realLinear,realSquares,Finset.sum_add_distrib]
  have sc (y:Vec p):realSquares I (affineLoads Q t i) τ y=(-t i/2)*realSquares I (Q i) τ y:=by
    simp [realSquares,affineLoads,Finset.mul_sum,mul_assoc]
  unfold sampleCap markedSample loadedNum loadedSc realMarkTotal
  simp_rw [lin,sc]
  simp only [Finset.sum_add_distrib,realLinear,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
    zero_add,←Finset.mul_sum]
  ring

theorem aggregate_slots {n k} (x:Rows n k) (τ:ℝ) (i:Fin k) (g:ℝ→ℝ) :
    modifiedStatistic τ g x i = iidTotal τ (.inl i) x/
       (1+iidTotal τ (.inr i) x/2+g (iidTotal τ (.inr i) x)) := by
  simp [modifiedStatistic,iidTotal,feature,degree,inv_pow,div_eq_mul_inv,mul_comm]

theorem scatter_lower {n k:ℕ} (hn:0<n) (x:Rows n k) (τ:ℝ) (i:Fin k) :
    -1 ≤ iidTotal τ (.inr i) x := by
  simp only [iidTotal,degree,feature,Sum.elim_inr,inv_pow,sq_sqrt (Nat.cast_nonneg n),
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have n0:0<(n:ℝ):=Nat.cast_pos.mpr hn
  have x0:=Finset.sum_nonneg (s:=Finset.univ) (fun j:Fin n=>fun _=>sq_nonneg (cutVec τ (x j) i))
  rw [mul_comm,←div_eq_mul_inv,le_div_iff₀ n0]
  linarith

def physCap (χ:ℝ→ℝ) (b:ℝ) (v:ℝ):=χ (v/b)*root0 v

theorem denominator_pos {χ:ℝ→ℝ} {b v:ℝ} (h:0<b) (h4:b≤1/4) (v1:-1≤v)
    (hχ:|χ (v/b)|≤1) (off:v/b∉Set.Icc (-2:ℝ) 2→χ (v/b)=0) :
    0<1+v/2+physCap χ b v := by
  by_cases mem : v/b ∈ Set.Icc (-2:ℝ) 2
  · have vm : -2*b≤v:=(le_div_iff₀ h).mp mem.1
    have sv:0<sqrt (1+v):=sqrt_pos.mpr (by linarith)
    have r : root0 v≤0:=by
      unfold root0;have eq:=sq_sqrt (show 0≤1+v by linarith)
      nlinarith [sq_nonneg v,show 0≤sqrt (1+v) from sqrt_nonneg _,
        mul_nonneg (show 0≤sqrt (1+v) by positivity) (by linarith:0≤1+v/2),
        sq_nonneg (sqrt (1+v)-1)]
    have z:=mul_le_mul_of_nonpos_right (le_trans (le_abs_self _) hχ) r
    change 0<1+v/2+χ (v/b)*root0 v
    rw [one_mul] at z
    dsimp only [root0] at z ⊢
    nlinarith only [z,sv]
  · simp [physCap,off mem]
    linarith

theorem ratio_selection {n p k:ℕ} (hn:0<n) (I:Finset (Fin p)) (e:Fin k↪Fin p)
    (mem:∀i,e i∈I) (sg t:Vec k) (signs:∀i,sg i*sg i=1) (τ b:ℝ) (bp:0<b) (b4:b≤1/4)
    (χ:ℝ→ℝ) (χb:∀y,|χ y|≤1) (off:∀y,y∉Set.Icc (-2:ℝ) 2→χ y=0) (strict:Fin k→Bool)
    (x:Rows n p):
    let N:=loadingN e sg (sqrt n)⁻¹
    let Q:=loadingS e (sqrt n)⁻¹
    sampleCap I N (affineLoads Q t) Q t τ b χ x∈event strict t ↔
     selectOriented e sg (modifiedStatistic τ (physCap χ b) x)∈event strict t :=by
  intro N Q
  rw [capCommutes e sg signs]
  apply forall_congr';intro i
  dsimp only [N,Q]
  rw [loaded_sample_cap,load_selected_N,load_selected_Q,selectedNum e sg signs I mem,selectedScatter e sg signs I mem,aggregate_slots]
  let y:=selectArray e sg x
  let v:=iidTotal τ (.inr i) y
  let u:=iidTotal τ (.inl i) y
  have pos:=denominator_pos bp b4 (scatter_lower hn y τ i) (χb _) (off _)
  change face _ _ (u-t i*(v/2+physCap χ b v)) ↔ face _ _ (u/(1+v/2+physCap χ b v))
  cases strict i <;> simp only [face,ite_false,ite_true,Bool.false_eq_true] <;>
    first | rw [le_div_iff₀ pos];constructor <;> intro w <;> linarith only [w] |
      rw [lt_div_iff₀ pos]; constructor <;> intro w <;> linarith only [w]

end SelfNormalized.CutProjection
end
end
