import SelfNormalized.Section838StripCoord
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 520000
def squareScatter {m p:ℕ} (n:ℕ) (j:Fin p) (x:Rows m p):ℝ:= (∑i,((x i j)^2-1))/n

def sqrow (j : Fin p) (x : Vec p) := x j ^2-1

theorem square_score (law : dataClass P M κ U) (j : Fin p) :
    HasScore (P:Measure (Vec p)) (sqrow j) (M+1) := by
  have s := (law.1 j).2.1
  have vi : Integrable (fun x : Vec p => x j ^2) (P:Measure (Vec p)) := by
    by_contra h
    rw [integral_undef h] at s
    norm_num at s
  have im : Integrable (fun x : Vec p => x j ^4 + 1) (P:Measure (Vec p)) :=
    (law.1 j).2.2.1.add (integrable_const _)
  have mm : Measurable (sqrow j) := by unfold sqrow; fun_prop
  have dom (x : Vec p) : (sqrow j x)^2 ≤ x j^4 + 1 := by
    unfold sqrow; nlinarith only [sq_nonneg (x j)]
  have i : Integrable (fun x => (sqrow j x)^2) (P:Measure (Vec p)) :=
    im.mono' (mm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x =>
      by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact dom x)
  refine ⟨mm,vi.sub (integrable_const _),?_,i,(integral_mono i im dom).trans ?_⟩
  · unfold sqrow
    rw [integral_sub vi (integrable_const _),s,integral_const]
    simp
  · rw [integral_add (law.1 j).2.2.1 (integrable_const _),integral_const]
    simpa using (law.1 j).2.2.2

theorem square_price [NeZero n] [NeZero m] [NeZero p] (law : dataClass P M κ U)
    (mn : 0 ≤ M) (sm : m ≤ n) (bal : n ≤ 3*m)
    (ss : |s| ≤ L₀*√(logSize n p)) (rn : 0 ≤ r) (j ℓ : Fin p) :
    let μ := tilt n m P s r ℓ
    Integrable (fun x=>(squareScatter n j x)^2) μ ∧
      (∫x,(squareScatter n j x)^2 ∂μ) ≤ markCost (M+1) (L₀*r) (L₀^2)*(logSize n p/n) := by
  intro μ
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  obtain ⟨vm,v2,vb⟩ := cut_risk law ℓ (r*√n/√(logSize n p))
  obtain ⟨a2,cap⟩ := cut_cap ss (le_refl _) rn ℓ
  let v := fun x : Vec p => cut (r*√n/√(logSize n p)) (x ℓ)
  let a := s/√n
  let Q := rowTilt P (fun x => a*v x) (measurable_const.mul vm) cap
  have eq : μ = Base.sample Q m := Base.sample_tilt_eq P (fun x => a*v x) (measurable_const.mul vm) cap m
  rw [eq]
  obtain ⟨vi,ve⟩ := tilted_feature (n:=m) (g:=v) (a:=a) (square_score law j) vm v2 vb cap
  have f (x : Rows m p) : (squareScatter n j x)^2=((m:ℝ)/n)^2*empirical (sqrow j) x ^2 := by
    unfold squareScatter empirical sqrow
    field_simp [mp.ne',np.ne'] <;> ring
  simp_rw [f]
  refine ⟨vi.const_mul _,?_⟩
  rw [integral_const_mul]
  have bd : ((m:ℝ)/n)^2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one np).mpr (Nat.cast_le.mpr sm))
  exact (mul_le_of_le_one_left (integral_nonneg fun x => sq_nonneg _) bd).trans
    (ve.trans (price_bound (by positivity : 0 ≤ M+1) bal (logSize_ge_one n p) a2))

#print axioms square_price

end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
