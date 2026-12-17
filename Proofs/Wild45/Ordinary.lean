import Wild45.Kernels
import Wild45.Inner
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

variable (T : Target)
def calibration (T : Target) (ν : ProbabilityMeasure ℝ) (u t : ℝ) :=
  localQ (K T ν) (base T t) u

theorem local_K (m : Weight ν) (t : ℝ) :
    Tendsto (fun u => calibration T ν u t) (𝓝 0) (𝓝 t) ∧
    ∀ᶠ u in 𝓝 0, K T ν u (calibration T ν u t) = base T t :=
  local_root (K T ν) (Kcont T m) (Kmono T m) (Kzero T m t)

theorem limit_level_eq (m : Weight ν) (ep : 0 < η)
    (ht : base T t ∈ Set.Icc (η/2) (1-η/2)) (e : K T ν u t = a) :
    limitLevel ν T η u a = base T t := by
  classical
  let S := {b ∈ Set.Icc (η/2) (1-η/2) | a ≤ k ν T u b}
  have j : base T t ∈ S := ⟨ht, by rw [kK T m u ((half_pos ep).trans_le ht.1), e]⟩
  have h : IsLeast S (base T t) := by
    refine ⟨j, ?_⟩
    intro b hb
    obtain ⟨y,hy⟩ := base_attain T ((half_pos ep).trans_le hb.1.1)
      (hb.1.2.trans_lt (by linarith))
    have p : 0 < base T y := hy.symm.trans_gt ((half_pos ep).trans_le hb.1.1)
    have w := hb.2
    rw [←hy,kK T m u p,←e] at w
    exact ((base_mono T).monotone ((Kmono T m u).le_iff_le.mp w)).trans_eq hy
  have ne : S.Nonempty := ⟨_,j⟩
  exact (if_pos ne).trans h.csInf_eq

theorem level_near (m : Weight ν) (ep : 0 < η)
    (ha : base T t ∈ Set.Ioo η (1-η)) :
    ∀ᶠ u in 𝓝 0, base T (calibration T ν u t) ∈ Set.Ioo (η/2) (1-η/2) ∧
      K T ν u (calibration T ν u t) = base T t := by
  obtain ⟨l,h⟩ := local_K T m t
  exact (((base_cont T).continuousAt.tendsto.comp l).eventually
    (isOpen_Ioo.mem_nhds (show base T t ∈ Set.Ioo (η/2) (1-η/2) from
      ⟨by linarith [ha.1],by linarith [ha.2]⟩))).and h

theorem single_expansion (m : Weight ν) (ep : 0 < η) :
    LocalExpansion (.single T ν) η := by
  intro t tp a
  dsimp only [side] at a
  have p := (base_level T tp).symm.trans_gt (ep.trans a.1)
  dsimp only [side,degree,leading,averaged]
  rw [←base_level T tp]
  have l : Tendsto (fun u => h4 T ν u t) (𝓝 0) (𝓝 (fourth T (raw ν 4) t)) := by
    rw [←h4_zero T m]
    exact ((h4_cont T m).comp (continuous_id.prodMk continuous_const)).tendsto 0
  apply fourth_limit (l:=linearTerm T t) (f:=fun u => action (.single T ν) η u (base T t)) l
  exact Eventually.of_forall (fun u => (hH T m u p).trans (Hexp T m u t))

def d4 (T : Target) (ν : ProbabilityMeasure ℝ) (t u : ℝ) :=
  let z := calibration T ν u t
  h4 T ν u z - k4 T ν u z - dr T z t * k4 T ν u z * u

theorem d4_limit (m : Weight ν) (t : ℝ) :
    Tendsto (d4 T ν t) (𝓝 0) (𝓝 ((1-raw ν 4)*fourth T (raw ν 4) t)) := by
  have l := (local_K T m t).1
  have id0 : Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) := tendsto_id
  have p := id0.prodMk_nhds l
  have lh := ((h4_cont T m).tendsto (0,t)).comp p
  have lk := ((k4_cont T m).tendsto (0,t)).comp p
  have lr := ((dr_cont T).tendsto (t,t)).comp (l.prodMk_nhds tendsto_const_nhds)
  have z := (lh.sub lk).sub ((lr.mul lk).mul id0)
  rw [h4_zero T m,k4zero T m] at z
  convert z using 2
  ring

theorem double_expansion (m : Weight ν) (ep : 0 < η) :
    LocalExpansion (.doubleFit T ν) η := by
  intro t tp a
  dsimp only [side] at a
  rw [←base_level T tp] at a
  dsimp only [side,degree,leading,averaged]
  rw [←base_level T tp]
  apply fourth_limit (l:=linearTerm T t)
    (f:=fun u => action (.doubleFit T ν) η u (base T t)) (d4_limit T m t)
  filter_upwards [level_near T m ep a] with u hu
  let z := calibration T ν u t
  have p : 0 < base T z := (half_pos ep).trans hu.1.1
  have e : K T ν u z = base T t := hu.2
  rw [action,limit_level_eq T m ep (Set.Ioo_subset_Icc_self hu.1) e,
    hH T m u p,Hexp T m]
  have l := ratio_eq T (linearTerm T) (dl T) z t
  rw [Kexp T m] at e
  have b : base T z - base T t = -k4 T ν u z*u^4 := by linarith
  rw [b] at l
  change base T z + linearTerm T z * u + h4 T ν u z*u^4 =
    base T t + linearTerm T t*u + (h4 T ν u z - k4 T ν u z -
      ratio T (linearTerm T) (dl T) z t * k4 T ν u z * u) * u^4
  linear_combination e + u*l

end Wild45
