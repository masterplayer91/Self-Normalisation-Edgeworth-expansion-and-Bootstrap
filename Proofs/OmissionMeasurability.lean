import PhysicalOmissionPrice
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
set_option maxRecDepth 2000
set_option maxHeartbeats 700000
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments

private theorem dilate_comp {p:ℕ}(c d:ℝ)(v:RawRow p):
    dilateRow c (dilateRow d v)=dilateRow (c*d) v:=by
  simp only [dilateRow,smul_smul,mul_pow]
private theorem norm_normalized {p:ℕ}(v:RawRow p){c:ℝ}(c1:1≤c)(cv:‖v‖≤c):
    ‖dilateRow c⁻¹ v‖≤1:=by
  have cp:0<c:=zero_lt_one.trans_le c1
  have small {E:Type}[SeminormedAddCommGroup E][NormedSpace ℝ E](t:E)(j:ℕ)(j1:1≤j)(tc:‖t‖≤c):
      ‖c⁻¹^j • t‖≤1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (inv_pos.mpr cp) _),inv_pow,inv_mul_le_one₀ (pow_pos cp _)]
    exact tc.trans (by simpa using pow_le_pow_right₀ c1 j1)
  have v1:=norm_fst_le v;have v2:=norm_snd_le v
  have c2:‖v.2‖≤c:=v2.trans cv
  have c3:‖v.2.2‖≤c:=(norm_snd_le _).trans c2
  change max ‖c⁻¹ • v.1‖ (max ‖c⁻¹^2 • v.2.1‖ (max ‖c⁻¹^3 • v.2.2.1‖ ‖c⁻¹^4 • v.2.2.2‖))≤1
  exact max_le (by simpa only [pow_one] using small v.1 1 le_rfl (v1.trans cv))
     (max_le (small v.2.1 2 (by decide) ((norm_fst_le _).trans c2)) (max_le
        (small v.2.2.1 3 (by decide) ((norm_fst_le _).trans c3))
        (small v.2.2.2 4 (by decide) ((norm_snd_le _).trans c3))))

/-- The omitted-row coefficient is globally continuous in the two raw marked
directions for all sufficiently small omission parameters. Normalization avoids
taking the supremum of a Taylor neighborhood over unbounded rows. -/
theorem continuous_omission_rows {p:ℕ}(i j:ℕ)(F:PathDomain p→ℝ)
    (reg:∀v:PairRow p,ContDiffAt ℝ (i+j+1:ℕ) F (anchor v))
    (sc:∀z c d v w,F (dilationA z c d v w)=F (dilationB z c d v w)):
    ∀ᶠ z:ℝ in 𝓝 0,Continuous (fun v:PairRow p=>paramRows i j F (z,v)):=by
  let K:=closedBall (0:PairRow p) 1
  have hk:IsCompact K:=isCompact_closedBall ..
  have good:∀ᶠ z:ℝ in 𝓝 0,∀v∈K,ContDiffAt ℝ (i+j+1:ℕ) F (((z,v),0),0):=by
    apply hk.eventually_forall_of_forall_eventually
    intro v hv
    have t:Continuous (fun w:ℝ×PairRow p=>((w,(0:ℝ)),(0:ℝ))):=(continuous_id.prodMk continuous_const).prodMk continuous_const
    have nn:(↑(i+j+1:ℕ):WithTop ℕ∞) ≠ ∞:=by generalize (i+j+1:ℕ)=k;simp
    exact t.continuousAt.tendsto.eventually ((reg v).eventually nn)
  filter_upwards [good] with z hz
  apply continuous_iff_continuousAt.2
  intro v
  let c:=2+‖v‖
  have cp:0<c:=by dsimp [c];positivity
  have c1:1≤c:=by dsimp [c];linarith only [norm_nonneg v]
  let w:=fun u:PairRow p=>dilatePair c⁻¹ c⁻¹ u
  have wc:Continuous w:=by
    unfold w dilatePair dilateRow;fun_prop
  have wk(u:PairRow p)(cu:‖u‖≤c):w u∈K:=by
    rw [mem_closedBall_zero_iff]
    exact max_le (norm_normalized u.1 c1 ((norm_fst_le u).trans cu)) (norm_normalized u.2 c1 ((norm_snd_le u).trans cu))
  have vs:‖v‖<c:=by dsimp [c];linarith
  have cn:ContinuousAt (fun a:PairRow p=>paramRows i j F (z,w a)) v:=
    ContinuousAt.comp (g:=paramRows i j F) (f:=fun a:PairRow p=>(z,w a)) (x:=v)
      (param_rows_local i j 1 (z,w v) (hz (w v) (wk v vs.le))).continuousAt
      (continuousAt_const.prodMk wc.continuousAt)
  have loc: (fun a:PairRow p=>paramRows i j F (z,a)) =ᶠ[𝓝 v]
        (fun a=>c^i*c^j*paramRows i j F (z,w a)):=by
    filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds vs)] with u hu
    have pair:dilatePair c c (w u)=u:=by simp [w,dilatePair,dilate_comp,cp.ne',dilateRow]
    let f:=fun b:RowPlane=>F (((z,w u),b.1),b.2)
    have arr:ContDiff ℝ (i+j:ℕ) (fun b:RowPlane=>(((z,w u),b.1),b.2)):=(contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    have s₀:ContDiffAt ℝ (i+j:ℕ) F (((z,w u),0),0):=
      (hz (w u) (wk u (le_of_lt hu))).of_le (by exact_mod_cast (show i+j ≤ i+j+1 by omega))
    have s:ContDiffAt ℝ (i+j:ℕ) f 0:=ContDiffAt.comp (g:=F) (f:=fun b:RowPlane=>(((z,w u),b.1),b.2)) 0 s₀ arr.contDiffAt
    calc
      paramRows i j F (z,u)=paramRows i j F (z,dilatePair c c (w u)):=by rw [pair]
      _=c^i*c^j*paramRows i j F (z,w u):=(coefficient_congr i j (Eventually.of_forall (sc z c c (w u)))).trans (coefficient_rescale i j f s c c)
  exact (continuousAt_const.mul cn).congr_of_eventuallyEq loc

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.continuous_omission_rows
