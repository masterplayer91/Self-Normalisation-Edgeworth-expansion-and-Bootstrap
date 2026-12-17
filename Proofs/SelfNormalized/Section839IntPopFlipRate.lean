import SelfNormalized.Section839IntPopFlip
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
set_option maxHeartbeats 1200000

open Set EvenFit.Moving
variable {f:Vec p→ℝ}
set_option maxHeartbeats 2500000

variable [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]

/-- Uniform cost of one column under the actual change of measure.
The tilt level z may vanish, regardless of the cutoff s. -/
theorem tilted_flip {z:ℝ} (law:dataClass P M κ U) (mn:0≤M) (rn:0≤r)
    (sc:HasScore (P:Measure (Vec p)) Y A) (an:0≤A)
    (gap:projectedGap P 1 u ρ) (up:0<u) (r0:0≤ρ) (r1:ρ<1)
    (bal₁:k+m≤3*k) (bal₂:k+m≤3*m)
    (ss:|z|≤L*√(logSize (k+m) p)) (s:ℝ) (j:Fin p) :
    let n:=k+m
    let D:=logSize n p
    let T:=profileCost (L*r) A u ρ
    let β:=D*(markCost A (L*r) (L^2)*(D/n))
    let C:=markCost (M+1) (L*r) (L^2)*(D/n)
    (tilt n n P z r j).real {x|changed n Y s j x} ≤
      (T+T)*(5*β+2*(|s|+0+1)*C+D^2/n):=by
  intro n D T β C
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos (k+m))
  have ep:0<D^2/n:=by positivity
  have ln:=nonneg_of_mul_nonneg_left ((abs_nonneg z).trans ss) (sqrt_pos.mpr dp)
  obtain ⟨vm,v2,vb⟩:=cut_risk law j (r*√n/√D)
  obtain ⟨a2,cap⟩:=cut_cap ss (le_refl _) rn j
  let v:=fun x:Vec p=>cut (r*√n/√D) (x j)
  let a:=z/√n
  let Q:=rowTilt P (fun x=>a*v x) (measurable_const.mul vm) cap
  have eq(l:ℕ):tilt n l P z r j=Base.sample Q l:=
    sample_tilt_eq P (fun x=>a*v x) (measurable_const.mul vm) cap l
  let W {l:ℕ} (x:Rows l p):=D*(empirical Y x)^2
  have wm(l:ℕ):Measurable (W (l:=l)):=by
    have:=sc.meas
    unfold W empirical;fun_prop
  have guard {l:ℕ} [NeZero l] (sm:l≤n) (x:Rows l p):(shift n Y x)^2≤W x:=by
    have lp:0<(l:ℝ):=Nat.cast_pos.mpr (NeZero.pos l)
    have id:shift n Y x=√D*((l:ℝ)/n)*empirical Y x:=by
      unfold shift empirical
      change √D*((∑i,Y (x i)))/n=_
      field_simp <;> ring
    rw [id,mul_pow,mul_pow,sq_sqrt dp.le]
    have bd : ((l:ℝ)/n)^2≤1 := pow_le_one₀ (by positivity) ((div_le_one np).mpr (Nat.cast_le.mpr sm))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right dp.le bd) (sq_nonneg _)
  have wh {l:ℕ} [NeZero l] (bal:n≤3*l) :
      Integrable W (Base.sample Q l) ∧ (∫x,W x ∂Base.sample Q l)≤β:=by
    obtain ⟨vi,ve⟩:=tilted_feature (n:=l) (g:=v) (a:=a) sc vm v2 vb cap
    refine ⟨vi.const_mul _,?_⟩
    unfold W
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (ve.trans (price_bound an bal (logSize_ge_one n p) a2)) dp.le
  have qh {l:ℕ} [NeZero l] (sm:l≤n) (bal:n≤3*l) :
      Integrable (fun x=>(squareHalf n j x)^2) (Base.sample Q l) ∧
      (∫x,(squareHalf n j x)^2 ∂Base.sample Q l) ≤ C := by
    rw [←eq]
    exact square_price law mn sm bal ss rn j j
  have y : Score P Y A := ⟨sc.meas,sc.int,sc.zero,⟨sc.meas.pow_const 2,fun _=>sq_nonneg _,sc.second,sc.est⟩⟩
  have cost {l:ℕ} (bal:n≤3*l):
      profile (Base.sample Q l) (adjusted n (s/(2*√n)) j Y) (D^2/n)≤T:=
    profile_adjusted j _ (measurable_const.mul vm) cap gap up r0 r1 (mul_nonneg ln rn) an y bal _
  have sm₁:k≤n:=Nat.le_add_right _ _
  have sm₂:m≤n:=Nat.le_add_left _ _
  have w₁:=wh bal₁
  have w₂:=wh bal₂
  have q₁:=qh sm₁ bal₁
  have q₂:=qh sm₂ bal₂
  rw [eq]
  apply (flip_crossing Q s j sc.meas ep (le_refl 0) W W (wm k) (wm m) (guard sm₁) (guard sm₂)
    w₁.1 w₂.1 w₁.2 w₂.2 q₁.1 q₂.1 q₁.2 q₂.2).trans
  refine mul_le_mul_of_nonneg_right (add_le_add (cost bal₂) (cost bal₁)) ?_
  unfold β C markCost
  positivity
#print axioms tilted_flip
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
