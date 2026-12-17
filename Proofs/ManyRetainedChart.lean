import ThirdDefectParity
import OmittedRowPaths
import HomogeneousRowWindow
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 1900
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian

abbrev ManyChart (p m:ℕ) := (ℝ×(Fin m→RawRow p))×(Fin m→ℝ)
def manyAnchor {p m:ℕ}(v:Fin m→RawRow p):ManyChart p m:=((0,v),0)
def axesChart {p m:ℕ}(R:Entries p)(w:ManyChart p m):Axes p:=manyAxes w.1.1 R w.1.2 w.2
def referenceChart {p m:ℕ}(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)
    (k:Fourth p)(g:Paired p)(w:ManyChart p m):ℝ:=retainedOrdinate w.1.1 R H q a C k0 k g w.1.2 w.2

theorem many_dilate {p m:ℕ}(z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)
    (k:Fourth p)(g:Paired p)(v:Fin m→RawRow p)(c u:Fin m→ℝ):
    retainedOrdinate z R H q a C k0 k g (fun i=>dilateRow (c i) (v i)) u =
    retainedOrdinate z R H q a C k0 k g v (fun i=>c i*u i) := by
  have d : manyAxes z R (fun i=>dilateRow (c i) (v i)) u=manyAxes z R v (fun i=>c i*u i):=by
    simp only [manyAxes,dilateRow,smul_smul,mul_pow];simp only [mul_comm (u _^2) (c _^2),mul_comm (u _^3) (c _^3),mul_comm (u _^4) (c _^4)]
  have e(s:Axes p):manyMean s (fun i=>dilateRow (c i) (v i)) u=manyMean s v (fun i=>c i*u i):=by
    funext j;apply congrArg (fun t:ℝ=>t/sqrt (s.2.1 j j));apply Finset.sum_congr rfl
    intro i _
    change u i*(c i*(v i).1 j)=_;ring
  dsimp only [retainedOrdinate];rw [d,e]

theorem many_mark_smooth {p m r:ℕ}(R:Entries p):ContDiff ℝ r (axesChart (m:=m) R):=by
  let X:=ManyChart p m
  have zu:ContDiff ℝ r (fun w:X=>w.1.1):=contDiff_fst.comp contDiff_fst
  have ru(i:Fin m):ContDiff ℝ r (fun w:X=>w.2 i):=(contDiff_apply ℝ ℝ i).comp contDiff_snd
  have rv(i:Fin m):ContDiff ℝ r (fun w:X=>w.1.2 i):=(contDiff_apply ℝ (RawRow p) i).comp (contDiff_snd.comp contDiff_fst)
  have s₂:=ContDiff.sum (s:=univ) (fun (i:Fin m) _=>((ru i).pow 2).smul (contDiff_fst.comp (contDiff_snd.comp (rv i))))
  have s₃:=ContDiff.sum (s:=univ) (fun (i:Fin m) _=>((ru i).pow 3).smul (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (rv i)))))
  have s₄:=ContDiff.sum (s:=univ) (fun (i:Fin m) _=>((ru i).pow 4).smul (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (rv i)))))
  exact zu.prodMk (((((contDiff_const.sub (contDiff_const.mul zu)).smul contDiff_const).add s₂).prodMk (s₃.prodMk s₄)))

/-- Genuine local smoothness, jointly in all retained rows and their
amplitudes, of the physical Gaussian integral; the number of retained rows
is arbitrary. -/
theorem many_ordinate_regular (p m r:ℕ)(r1:1≤r)(R H:Entries (p+1))(diag:∀i,R i i=1)(hd:0<Matrix.det H)
    (a C:ℝ)(q:Entries (p+1)×ℝ→ℝ)(k0:Entries (p+1)→ℝ)(k:Fourth (p+1))(g:Paired (p+1))
    (qm:Measurable q)(s0:Measurable k0)(sk:∀c,Measurable (fun S=>k S c))(sg:∀c l,Measurable (fun S=>g S c l))
    (qr:ContDiffAt ℝ r q (R,a))(r0:ContDiffAt ℝ r k0 R)
    (rk:∀c,ContDiffAt ℝ r (fun S=>k S c) R)(rg:∀c l,ContDiffAt ℝ r (fun S=>g S c l) R)
    (qp:0<q (R,a))(qc:q (R,a)<C)(v:Fin m→RawRow (p+1)):
    ContDiffAt ℝ r (referenceChart (m:=m) R H q a C k0 k g) (manyAnchor v):=by
  let X:=ManyChart (p+1) m
  let b: X:=manyAnchor v
  letI : MeasurableSpace X:=borel _
  letI : BorelSpace X:=⟨rfl⟩
  letI : FiniteDimensional ℝ (Tensor (p+1) 3):=FiniteDimensional.finiteDimensional_pi ℝ
  letI : FiniteDimensional ℝ (Tensor (p+1) 4):=FiniteDimensional.finiteDimensional_pi ℝ
  letI : FiniteDimensional ℝ (Tensor (p+1) 3 × Tensor (p+1) 4):=Module.Finite.prod
  letI : FiniteDimensional ℝ (Entries (p+1) × Tensor (p+1) 3 × Tensor (p+1) 4):=Module.Finite.prod
  letI : FiniteDimensional ℝ (RawRow (p+1)):=Module.Finite.prod
  letI : FiniteDimensional ℝ (Fin m→RawRow (p+1)):=inferInstance
  letI : FiniteDimensional ℝ (ℝ×(Fin m→RawRow (p+1))):=Module.Finite.prod
  letI : FiniteDimensional ℝ X:=Module.Finite.prod
  let S:=axesChart (m:=m) R
  have base:S b=baseAxes R:=by simp [S,b,axesChart,manyAxes,manyAnchor,baseAxes]
  have pos(i):0<R i i:=by rw [diag i];norm_num
  have sm:ContDiff ℝ r S:=many_mark_smooth R
  have root(i):ContDiffAt ℝ r (fun w:X=>sqrt ((S w).2.1 i i)) b:=by
    have d:ContDiff ℝ r (fun s:Axes (p+1)=>s.2.1 i i):=(contDiff_apply ℝ ℝ i).comp ((contDiff_apply ℝ (Vec (p+1)) i).comp (contDiff_fst.comp contDiff_snd))
    apply ((d.comp sm).contDiffAt).sqrt
    change (S b).2.1 i i≠0
    rw [base];exact (pos i).ne'
  let V:=fun w:X=>manyMean (S w) w.1.2 w.2
  let T:=fun w:X=>manyPrecision (m:=m) w.1.1 H (S w)
  have hV:ContDiffAt ℝ r V b:=by
    apply contDiffAt_pi.mpr;intro i
    apply ContDiffAt.div _ (root i) (by rw [base];exact (sqrt_pos.mpr (pos i)).ne')
    apply ContDiffAt.sum;intro j _
    exact ((contDiff_apply ℝ ℝ j).comp contDiff_snd |>.contDiffAt).mul
      ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp ((contDiff_apply ℝ (RawRow (p+1)) j).comp (contDiff_snd.comp contDiff_fst))) |>.contDiffAt)
  have hT:ContDiffAt ℝ r T b:=by
    apply contDiffAt_pi.mpr;intro i;apply contDiffAt_pi.mpr;intro j
    exact (((root i).mul contDiffAt_const).mul (root j)).div (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_fst.comp b contDiffAt_fst))) (by simp [b,manyAnchor])
  have hb:T b=H:=by ext i j;dsimp only [T,manyPrecision];rw [base];simp [b,manyAnchor,baseAxes,diag]
  have det:0<Matrix.det (T b):=by rw [hb];exact hd
  let dens:=fun w:Vec (p+1)×X=>gaussianKernel (T w.2) (V w.2) w.1
  have df(w:X):Continuous (fun y=>dens (y,w)):=kernel_continuous (T w) (V w)
  have rgk(y:Vec (p+1)):ContDiffAt ℝ r dens (y,b):=kernel_local T V b det hT hV y
  have out:=finite_fitted_family (E:=X) p r r1 R pos a q k0 k g qm s0 sk sg qr r0 rk rg qp qc b S sm.continuous.measurable base sm.contDiffAt
       dens df rgk
  exact out
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.many_ordinate_regular
