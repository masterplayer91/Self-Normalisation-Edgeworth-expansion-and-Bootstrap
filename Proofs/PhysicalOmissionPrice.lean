import FiniteOmissionParity

open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 700000
set_option maxRecDepth 1800

/-- Physical radius of one row from its population/reference numerator, true
scatter and moments. This yields bounded normalized marks for either choice. -/
def rowRadius {p:ℕ}(R:Entries p)(x w:Vec p):ℝ:=1+‖R‖+‖x‖+‖w‖
def chosenRow {p:ℕ}(R:Entries p)(x w:Vec p)(real:Bool):RawRow p:=
  (if real then x else w,lowerScatter R x real,upperMark 3 x real,upperMark 4 x real)

theorem bounded_dilated_choice {p:ℕ}(R:Entries p)(x w:Vec p)(b:Bool):
    let c:=rowRadius R x w
    1≤c ∧ ∃v:RawRow p,‖v‖≤1 ∧ dilateRow c v=chosenRow R x w b:=by
  intro c
  have c1:1≤c:=by dsimp [c,rowRadius];linarith only [norm_nonneg R,norm_nonneg w,norm_nonneg x]
  have cp:0<c:=zero_lt_one.trans_le c1
  have cx:‖x‖≤c:=by dsimp [c,rowRadius];linarith only [norm_nonneg R,norm_nonneg w]
  have cw:‖w‖≤c:=by dsimp [c,rowRadius];linarith only [norm_nonneg R,norm_nonneg x]
  have cR:‖R‖≤c^2:=by
    have t:‖R‖≤c:=by dsimp [c,rowRadius];linarith only [norm_nonneg x,norm_nonneg w]
    exact t.trans (by simpa using (pow_le_pow_right₀ c1 (show 1≤2 by decide)))
  have normMark(d:ℕ):‖mark d x‖≤c^d:=by
    apply (pi_norm_le_iff_of_nonneg (pow_nonneg cp.le _)).2
    intro j
    change |∏i:Fin d,x (j i)| ≤ _
    rw [abs_prod]
    simpa using prod_le_prod (s:=univ) (g:=fun _:Fin d=>c) (fun _ _=>abs_nonneg _) (fun i _=>(norm_le_pi_norm x (j i)).trans cx)
  let v:=chosenRow R x w b
  have N:‖v.1‖≤c:=by cases b <;> simp [v,chosenRow,cx,cw]
  have S:‖v.2.1‖≤c^2:=by
    cases b
    · exact cR
    · apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2;intro i
      apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2;intro j
      change |x i*x j|≤_
      rw [abs_mul,pow_two]
      exact mul_le_mul ((norm_le_pi_norm x i).trans cx) ((norm_le_pi_norm x j).trans cx) (abs_nonneg _) cp.le
  have T(d:ℕ):‖upperMark d x b‖≤c^d:=by cases b <;> simp [upperMark,normMark,pow_nonneg cp.le]
  refine ⟨c1,dilateRow c⁻¹ v,?_,?_⟩
  · have shrink {E:Type}[SeminormedAddCommGroup E][NormedSpace ℝ E] (m:ℕ)(v:E)(h:‖v‖≤c^m):
        ‖c⁻¹^m • v‖≤1:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (inv_pos.mpr cp) _),inv_pow,inv_mul_le_one₀ (pow_pos cp _)];exact h
    change max ‖c⁻¹ • v.1‖ (max ‖c⁻¹^2 • v.2.1‖ (max ‖c⁻¹^3 • v.2.2.1‖ ‖c⁻¹^4 • v.2.2.2‖))≤1
    have a:‖c⁻¹ • v.1‖≤1:=by
      have b:‖v.1‖≤c^1:=by simpa only [pow_one] using N
      simpa only [pow_one] using shrink (E:=Vec p) 1 v.1 b
    have b:=shrink (E:=Entries p) 2 v.2.1 S
    have d:=shrink (E:=Tensor p 3) 3 v.2.2.1 (T 3)
    have e:=shrink (E:=Tensor p 4) 4 v.2.2.2 (T 4)
    exact max_le a (max_le b (max_le d e))
  · simp [dilateRow,smul_smul,←mul_pow,cp.ne',v]

theorem compact_contrast_omission {p:ℕ}(i l:ℕ)(j:ℝ)(R H:Entries (p+1))
    (diag:∀i,R i i=1)(hd:0<Matrix.det H)(q:Entries (p+1)×ℝ→ℝ)
    (a C:ℝ)(k0:Entries (p+1)→ℝ)(k:Fourth (p+1))(g:Paired (p+1))
    (qr:ContDiff ℝ (i+l+1:ℕ) q)(r0:ContDiff ℝ (i+l+1:ℕ) k0)
    (rk:∀c,ContDiff ℝ (i+l+1:ℕ) (fun S=>k S c))(rg:∀c d,ContDiff ℝ (i+l+1:ℕ) (fun S=>g S c d))
    (qp:0<q (R,a))(qc:q (R,a)<C):
    let D:=fittedContrast j R H q a C k0 k g
    ∃B:ℝ,0≤B ∧ ∀ᶠ z:ℝ in 𝓝 0,∀x y s t:Vec (p+1),∀b e:Bool,
      let v:PairRow (p+1):=(chosenRow R x s b,chosenRow R y t e)
      |paramRows i l D (z,v)-paramRows i l D (0,v)|≤B * |z| * (rowRadius R x s)^i*(rowRadius R y t)^l:=by
  intro D
  let K:=closedBall (0:PairRow (p+1)) 1
  have hK:IsCompact K:=isCompact_closedBall ..
  have reg(v:PairRow (p+1)):ContDiffAt ℝ (i+l+1:ℕ) D (anchor v):=by
    have F:=reference_ordinate_regular p (i+l+1) (by omega) j R H diag hd a C q k0 k g qr.continuous.measurable
      r0.continuous.measurable (fun c=>(rk c).continuous.measurable) (fun c d=>(rg c d).continuous.measurable)
      qr.contDiffAt r0.contDiffAt (fun c=>(rk c).contDiffAt) (fun c d=>(rg c d).contDiffAt) qp qc v
    have G:=reference_ordinate_regular p (i+l+1) (by omega) j R H diag hd a C q (fun _=>0) (fun _ _=>0)
      (fun _ _ _=>0) qr.continuous.measurable measurable_const (fun _=>measurable_const) (fun _ _=>measurable_const)
      qr.contDiffAt contDiffAt_const (fun _=>contDiffAt_const) (fun _ _=>contDiffAt_const) qp qc v
    exact F.sub G
  have sc(z c d:ℝ)(v:PairRow (p+1))(w:RowPlane):D (dilationA z c d v w)=D (dilationB z c d v w):=by
    dsimp only [D,fittedContrast]
    rw [ordinate_dilate,ordinate_dilate]
  obtain ⟨B,Bp,bound⟩:=weighted_omission_window i l D K hK (fun v _=>reg v) sc
  refine ⟨B,Bp,?_⟩
  filter_upwards [bound] with z hz
  intro x y s t b e v
  obtain ⟨c,V,Vs,Vr⟩:=bounded_dilated_choice R x s b
  obtain ⟨d,W,Ws,Wr⟩:=bounded_dilated_choice R y t e
  have pair:(V,W)∈K:=by
    rw [mem_closedBall_zero_iff];exact max_le Vs Ws
  have same:dilatePair (rowRadius R x s) (rowRadius R y t) (V,W)=v:=Prod.ext Vr Wr
  have val:=hz (V,W) pair (rowRadius R x s) (rowRadius R y t)
  rwa [same,abs_of_nonneg (zero_le_one.trans c),abs_of_nonneg (zero_le_one.trans d)] at val

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.compact_contrast_omission
