import OrthantChart
import SmoothCriticalRadius
import ScatterCubeCritical
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal BigOperators ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil covariance_precision_bounds)

def upperPrecisionRadius {p:ℕ}(s:Entries p×ℝ):ℝ:=Rank.lowerQuantile (fun t=>ortCdf (s.1,t)) s.2
def upperScatterRadius {p:ℕ}(s:Entries p×ℝ):ℝ:=upperPrecisionRadius (CubeDensityChart.invEntries (CubeDensityChart.corrEntries s.1),s.2)

theorem chart_at_law {p:ℕ}(A J:M p)(inv:J*gram A=1)(z:ℝ):ortCdf (J,z)=diagonalCdf A false z:=by
  rw [diagonalCdf,factorLaw_boundary _ _ (test_meas _ _ _),PositiveScalar.gaussianBoundary_precision A J inv _ (test_meas _ _ _)];rfl

theorem radius_at_law {p:ℕ}(A J:M p)(inv:J*gram A=1)(a:ℝ):
  upperPrecisionRadius (J,a)=critical A false a:=by
  unfold upperPrecisionRadius critical
  simp_rw [chart_at_law A J inv]

theorem strict_positive_shape {p:ℕ}(H:M (p+1))(ih:Integrable (shape H)):
    StrictMono (fun t=>ortCdf (H,t)):=by
  intro s t st
  have den:0<∫x,shape H x:=integral_exp_pos ih
  apply div_lt_div_of_pos_right _ den
  have sub:testSet (p:=p+1) false s⊆testSet false t:=fun x h i=>(h i).trans st.le
  let D:=testSet (p:=p+1) false t\testSet false s
  let L:=Set.univ.pi (fun _:Fin (p+1)=>Ioo s t)
  have Lpos:0<volume L:=by rw [show volume L=∏_:Fin (p+1),volume (Ioo s t) by rw [←volume_pi_pi]];simp [Real.volume_Ioo,ENNReal.ofReal_pos.2 (sub_pos.mpr st),ne_of_gt (ENNReal.ofReal_pos.2 (sub_pos.mpr st))];exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.2 (sub_pos.mpr st)).ne')
  have incl:L⊆D:=by
    intro x hx
    have h(i:Fin (p+1)):x i∈Ioo s t:=hx i (Set.mem_univ _)
    exact ⟨fun i=>(h i).2.le,fun he=>(not_le.mpr (h 0).1) (he 0)⟩
  have pos:0<∫x in D,shape H x:=by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun x=>(exp_pos _).le)) ih.integrableOn).2
    have sup:Function.support (shape H)=Set.univ:=by ext x;simp [Function.mem_support,shape,exp_ne_zero]
    change 0<volume (Function.support (shape H) ∩ D)
    rw [sup,Set.univ_inter];exact Lpos.trans_le (measure_mono incl)
  rw [show (∫x in D,shape H x)=(∫x in testSet false t,shape H x)-(∫x in testSet false s,shape H x) from integral_diff (test_meas _ _ _) ih.integrableOn sub] at pos
  exact sub_pos.mp pos

theorem local_shape_integrable {p:ℕ}(J:M p)(a:ℝ){l:ℝ}(lp:0<l)(lo:∀x,l*qsize x≤bil J x x):
    ∀ᶠq:Entries p×ℝ in 𝓝 (J,a), Integrable (shape (Matrix.of q.1)):=by
  let δ:=l/(2*(1+(p:ℝ)^2))
  have dp:0<δ:=by dsimp [δ];positivity
  have budget:(p:ℝ)^2*δ≤l/2:=by dsimp [δ];rw [←mul_div_assoc];apply (div_le_iff₀ (by positivity)).2;nlinarith only [lp]
  have close:∀ᶠq:Entries p×ℝ in 𝓝 (J,a),∀i j,|q.1 i j-J i j|<δ:=by
    apply eventually_all.mpr;intro i;apply eventually_all.mpr;intro j
    have cc:Continuous (fun q:Entries p×ℝ=>q.1 i j):=(continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    simpa only [Metric.mem_ball,Real.dist_eq] using (cc.tendsto (J,a)).eventually (Metric.ball_mem_nhds (J i j) dp)
  filter_upwards [close] with q hq
  apply shape_int _ (half_pos lp);intro x
  have b:=entry_form (Matrix.of q.1-J) (fun i j=>(hq i j).le) x
  have eq:bil (Matrix.of q.1-J) x x=bil (Matrix.of q.1) x x-bil J x x:=by simp [bil,Matrix.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [eq] at b
  have bc:=b.trans (mul_le_mul_of_nonneg_right budget (Finset.sum_nonneg (fun i _=>sq_nonneg (x i))))
  linarith [lo x,(abs_le.mp bc).1]

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.strict_positive_shape
