import Wild45.CLT
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

open Finset

structure Design where
  n : ℕ
  i : Fin n
  X : Rows n 1

namespace Design

def z (p : Design) (j : Fin p.n) := p.X j 0 / √(p.n:ℝ)
def marked (p : Design) := p.z p.i
def coef (p : Design) (j : Fin p.n) := if j=p.i then 0 else p.z j
def var (p : Design) := varianceSum p.coef
def four (p : Design) := ∑ j, p.coef j ^ 4
def total (p : Design) := ∑ j, p.z j
def inv (p : Design) := (p.n:ℝ)⁻¹
def drift (p : Design) := p.total^2 * p.inv
def defect (u : ℝ) (p : Design) :=
  p.inv + |p.marked-u| + |p.var-1| + p.four + p.drift

theorem np (p : Design) : 0 < (p.n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt p.i.isLt
theorem ip (p : Design) : 0 < p.inv := inv_pos.mpr p.np
theorem fp (p : Design) : 0 ≤ p.four := sum_nonneg fun _ _ => by positivity
theorem dp (p : Design) : 0 ≤ p.drift := mul_nonneg (sq_nonneg _) p.ip.le
theorem nonneg (u : ℝ) (p : Design) : 0 ≤ defect u p := by
  unfold defect; linarith [p.ip,p.fp,p.dp,abs_nonneg (p.marked-u),abs_nonneg (p.var-1)]

def near (u : ℝ) := Filter.comap (defect u) (𝓝 0)
instance (u : ℝ) : (near u).IsCountablyGenerated := by unfold near;infer_instance
theorem defect_lim (u : ℝ) : Tendsto (defect u) (near u) (𝓝 0) := tendsto_comap
theorem neigh {f : Design → ℝ} (h : ∀ p, |f p-t| ≤ defect u p) :
    Tendsto f (near u) (𝓝 t) := by
  apply Metric.tendsto_nhds.mpr; intro ε ep
  filter_upwards [(defect_lim u).eventually (gt_mem_nhds ep)] with p hp
  rw [Real.dist_eq];exact (h p).trans_lt hp

theorem lim_inv (u : ℝ) : Tendsto inv (near u) (𝓝 0) := by
  apply neigh;intro p;rw [sub_zero,abs_of_pos p.ip,defect]
  linarith [p.fp,p.dp,abs_nonneg (p.marked-u),abs_nonneg (p.var-1)]
theorem lim_mark (u : ℝ) : Tendsto marked (near u) (𝓝 u) := by
  apply neigh;intro p;rw [defect];linarith [p.fp,p.dp,p.ip,abs_nonneg (p.var-1)]
theorem lim_var (u : ℝ) : Tendsto var (near u) (𝓝 1) := by
  apply neigh;intro p;rw [defect];linarith [p.fp,p.dp,p.ip,abs_nonneg (p.marked-u)]
theorem lim_four (u : ℝ) : Tendsto four (near u) (𝓝 0) := by
  apply neigh;intro p;rw [sub_zero,abs_of_nonneg p.fp,defect]
  linarith [p.ip,p.dp,abs_nonneg (p.marked-u),abs_nonneg (p.var-1)]
theorem lim_drift (u : ℝ) : Tendsto drift (near u) (𝓝 0) := by
  apply neigh;intro p;rw [sub_zero,abs_of_nonneg p.dp,defect]
  linarith [p.ip,p.fp,abs_nonneg (p.marked-u),abs_nonneg (p.var-1)]

theorem lim_third (u : ℝ) : Tendsto (fun p => thirdSum p.coef) (near u) (𝓝 0) := by
  have h := ((lim_var u).mul (lim_four u)).sqrt
  simp only [mul_zero,Real.sqrt_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun p => sum_nonneg fun j _ => by positivity) ?_
  intro p
  apply Real.le_sqrt_of_sq_le
  have c := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin p.n))
    (fun j => |p.coef j|) (fun j => p.coef j ^ 2)
  simpa only [thirdSum,var,varianceSum,four,show ∀ x:ℝ, |x| * x^2 = |x|^3 by
    intro x;rw [show |x|^3 = |x| * |x|^2 by ring,sq_abs],sq_abs,←pow_mul] using c

theorem split (p : Design) (f : ℝ → ℝ) (f0 : f 0 = 0) :
    (∑ j, f (p.z j)) = f p.marked + ∑ j, f (p.coef j) := by
  rw [←add_sum_erase _ _ (mem_univ p.i)]
  have e : f (p.coef p.i) = 0 := by simp [coef,f0]
  conv_rhs => rw [←add_sum_erase _ (fun j => f (p.coef j)) (mem_univ p.i),e,zero_add]
  congr 1
  exact sum_congr rfl fun j hj => by simp [coef,(mem_erase.mp hj).1]

theorem full (p : Design) : (∑ j,p.z j^2) = p.marked^2 + p.var :=
  p.split (fun x => x^2) (by norm_num)
theorem total_identity (p : Design) :
    p.total = p.marked + ∑ j, p.coef j := p.split id rfl

theorem scalar (p : Design) (T : Target) :
    maximum T p.X = coordScore T (p.total/√(p.marked^2+p.var)) := by
  have un : (univ : Finset (Fin 1)) = {0} := by ext j; simp [Subsingleton.elim j 0]
  have pn := p.np
  simp only [maximum,un,sup'_singleton,component,columnNorm]
  rw [← p.full]
  unfold total z
  simp_rw [div_pow,Real.sq_sqrt pn.le,←sum_div]
  rw [Real.sqrt_div (by positivity),div_div_div_cancel_right₀ (by positivity)]
end Design

end Wild45
