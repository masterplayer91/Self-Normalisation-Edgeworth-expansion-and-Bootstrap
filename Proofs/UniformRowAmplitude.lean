import ActualRetainedDefects
import SpatialJacobian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
open Real Set Finset Metric Filter
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open ShapeInverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev RowShape (E:Type*) := Fin 4→E
def amplitudeBump : ContDiffBump (0:ℝ):=⟨1,2,by norm_num,by norm_num⟩
def rowCurve (v:RowShape E)(t:ℝ):E:=∑i:Fin 4,t^(i.val+1) • v i
def liftedAmplitude (v:RowShape E)(w:ℝ)(f:E→ℝ)(x:E×ℝ):ℝ:=
  amplitudeBump x.2 * f (x.1+rowCurve v x.2)+(1-amplitudeBump x.2)*f (x.1+rowCurve v w)

theorem lift_at_endpoint (v:RowShape E)(w:ℝ)(f:E→ℝ)(z:E):
    liftedAmplitude v w f (z,w)=f (z+rowCurve v w):=by unfold liftedAmplitude;ring

theorem lift_near_zero (v:RowShape E)(w:ℝ)(f:E→ℝ)(z:E):
    liftedAmplitude v w f =ᶠ[𝓝 (z,0)] fun x=>f (x.1+rowCurve v x.2):=by
  have e:∀ᶠ x:E×ℝ in 𝓝 (z,0), ‖x.2‖<1:=by
    apply (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const);simp
  filter_upwards [e] with x hx
  have hx':x.2∈closedBall (0:ℝ) amplitudeBump.rIn:=by simpa [amplitudeBump,mem_closedBall,dist_zero_right] using hx.le
  simp [liftedAmplitude,amplitudeBump.one_of_mem_closedBall hx']

private def universalRow (v:RowShape E×(E×ℝ)):E:=v.2.1+rowCurve v.1 v.2.2
private theorem universal_smooth (r:ℕ):ContDiff ℝ r (universalRow (E:=E)):=by
  unfold universalRow rowCurve
  apply (contDiff_fst.comp contDiff_snd).add
  apply ContDiff.sum;intro i _
  exact ((contDiff_snd.comp contDiff_snd).pow (i.val+1)).smul ((contDiff_apply ℝ E i).comp contDiff_fst)

private theorem curve_smooth (v:RowShape E)(r:ℕ):ContDiff ℝ r (fun x:E×ℝ=>x.1+rowCurve v x.2):=by
  exact (universal_smooth r).comp (contDiff_const.prodMk contDiff_id)

theorem lifted_contDiff (v:RowShape E)(w:ℝ){f:E→ℝ}{r:ℕ}(sf:ContDiff ℝ r f):
    ContDiff ℝ r (liftedAmplitude v w f):=by
  have cb:ContDiff ℝ r (fun x:E×ℝ=>amplitudeBump x.2):=amplitudeBump.contDiff.comp contDiff_snd
  exact (cb.mul (sf.comp (curve_smooth v r))).add ((contDiff_const.sub cb).mul (sf.comp (contDiff_fst.add contDiff_const)))

private theorem compactConstants {X Y:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup Y][NormedSpace ℝ Y]
    (r:ℕ){g:X→Y}(sm:ContDiff ℝ r g)(K:Set X)(kc:IsCompact K):
    ∃C:ℝ,1≤C ∧ ∀i≤r,∀x∈K,‖iteratedFDeriv ℝ i g x‖≤C:=by
  choose B bb using fun i:Fin (r+1)=>kc.exists_bound_of_continuousOn
    ((sm.continuous_iteratedFDeriv (by exact_mod_cast (show i.val≤r by omega))).continuousOn)
  refine ⟨1+∑i,|B i|,by have h:=sum_nonneg (s:=univ) (fun i _=>abs_nonneg (B i));linarith,?_⟩
  intro i ir x hx
  let j:Fin (r+1):=⟨i,by omega⟩
  have ss:=single_le_sum (s:=univ) (fun j _=>abs_nonneg (B j)) (mem_univ j)
  exact (bb j x hx).trans ((le_abs_self _).trans (by linarith))

private theorem productJets {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]{r j:ℕ}
    (jr:j≤r){f g:X→ℝ}(sf:ContDiff ℝ r f)(sg:ContDiff ℝ r g)(x:X){B C:ℝ}
    (bp:0≤B)(cp:0≤C)(bf:∀i≤j,‖iteratedFDeriv ℝ i f x‖≤B)(bg:∀i≤j,‖iteratedFDeriv ℝ i g x‖≤C):
    ‖iteratedFDeriv ℝ j (fun y=>f y*g y) x‖≤(2:ℝ)^r*B*C:=by
  apply (norm_iteratedFDeriv_mul_le sf sg x (by exact_mod_cast jr)).trans
  calc _ ≤ ∑i∈range (j+1),(j.choose i:ℝ)*B*C:=by
          apply sum_le_sum;intro i hi
          have le:i≤j:=by simpa [Nat.lt_succ_iff] using mem_range.mp hi
          gcongr <;> first | exact bf i le | exact bg _ (Nat.sub_le ..)
       _ = (2:ℝ)^j*B*C:=by
          rw [←sum_mul,←sum_mul];norm_cast;rw [Nat.sum_range_choose]
       _ ≤ _:=by gcongr <;> norm_num

/-- The uniform constant is independent of the frozen endpoint w. Its value
may be arbitrarily large. Shrink the row only inside the analytic extension;
the actual statistical experiment and its endpoint remain exact. -/
theorem uniform_amplitude_lift [FiniteDimensional ℝ E] (r:ℕ):
    ∃K:ℝ,1≤K ∧ ∀v:RowShape E,‖v‖≤1→∀w:ℝ,∀f:E→ℝ,∀H:ℝ,0≤H→ContDiff ℝ r f→
    (∀i≤r,∀z,‖iteratedFDeriv ℝ i f z‖≤H)→∀i≤r,∀x,
       ‖iteratedFDeriv ℝ i (liftedAmplitude v w f) x‖≤K*H:=by
  let K₀:Set (RowShape E×(E×ℝ)):=closedBall 0 3
  obtain ⟨B,b1,bB⟩:=compactConstants r (universal_smooth (E:=E) r) K₀ (isCompact_closedBall ..)
  obtain ⟨D,d1,dB⟩:=compactConstants r (g:=fun t:ℝ=>amplitudeBump t) amplitudeBump.contDiff (closedBall 0 3) (isCompact_closedBall ..)
  obtain ⟨D',d1',dB'⟩:=compactConstants r (g:=fun t:ℝ=>1-amplitudeBump t) (contDiff_const.sub amplitudeBump.contDiff) (closedBall 0 3) (isCompact_closedBall ..)
  let A:(E×ℝ)→L[ℝ](RowShape E×(E×ℝ)):=(0:(E×ℝ)→L[ℝ]RowShape E).prod (ContinuousLinearMap.id ℝ (E×ℝ))
  let T:(E×ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ E ℝ
  let P:(E×ℝ)→L[ℝ]E:=ContinuousLinearMap.fst ℝ E ℝ
  have a1:‖A‖≤1:=A.opNorm_le_bound zero_le_one (fun x=>by simp [A,Prod.norm_def])
  have t1:‖T‖≤1:=T.opNorm_le_bound zero_le_one (fun x=>by simp [T,Prod.norm_def])
  have p1:‖P‖≤1:=P.opNorm_le_bound zero_le_one (fun x=>by simp [P,Prod.norm_def])
  let L:ℝ:=r.factorial*B^r
  let K:ℝ:=1+(2:ℝ)^r*(D*L+D')
  have lp:0≤L:=by dsimp [L];positivity
  have kp:1≤K:=by dsimp only [K]; apply le_add_of_nonneg_right;positivity
  refine ⟨K,kp,?_⟩;intro v hv w f H hp sf bf j jr x
  let Fr:=fun y:(E×ℝ)=>f (y.1+rowCurve v w)
  have sr:ContDiff ℝ r Fr:=sf.comp (contDiff_fst.add contDiff_const)
  have br(i)(ir:i≤r)(y:(E×ℝ)):‖iteratedFDeriv ℝ i Fr y‖≤H:=by
    have b:=affine_jet_norm ir f sf P p1 (rowCurve v w) y
    simpa only [Fr,P,add_comm (rowCurve v w)] using b.trans (bf i ir _)
  by_cases near:‖x.2‖≤3
  · let base:(E×ℝ):=(0,x.2)
    let off:(E×ℝ):=(x.1,0)
    let F:=fun y:E=>f (x.1+y)
    have ss:ContDiff ℝ r F:=sf.comp (contDiff_const.add contDiff_id)
    have bs(i)(ir:i≤r)(z:E):‖iteratedFDeriv ℝ i F z‖≤H:=by
      dsimp only [F];rw [iteratedFDeriv_comp_add_left];exact bf i ir _
    let var:=fun y:(E×ℝ)=>y.1+rowCurve v y.2
    have vs:ContDiff ℝ r var:=curve_smooth v r
    have av(i)(ir:i≤r):‖iteratedFDeriv ℝ i var base‖≤B:=by
      have t:=affine_jet_norm ir (universalRow (E:=E)) (universal_smooth r) A a1 (v,0) base
      have mem:((v,0)+A base)∈K₀:=by
        simp only [K₀,mem_closedBall,dist_zero_right,A,ContinuousLinearMap.prod_apply,ContinuousLinearMap.zero_apply,ContinuousLinearMap.id_apply,Prod.mk_add_mk,add_zero,zero_add,Prod.norm_def,base,norm_zero,max_le_iff]
        exact ⟨by linarith,by constructor <;> linarith⟩
      simpa only [A,ContinuousLinearMap.prod_apply,ContinuousLinearMap.zero_apply,ContinuousLinearMap.id_apply,
        Prod.mk_add_mk,add_zero,zero_add,universalRow,var] using t.trans (bB i ir _ mem)
    have cB(i)(ir:i≤r):‖iteratedFDeriv ℝ i (F∘var) base‖≤L*H:=by
      have cmp:=norm_iteratedFDeriv_comp_le ss vs (by exact_mod_cast ir) base
        (fun j ji=>bs j (ji.trans ir) _) (D:=B) (fun j jp ji=>(av j (ji.trans ir)).trans (by simpa using (pow_le_pow_right₀ b1 jp)))
      have fac:(i.factorial:ℝ)≤r.factorial:=by exact_mod_cast Nat.factorial_le ir
      exact cmp.trans (by dsimp only [L];rw [mul_right_comm];gcongr <;> assumption)
    let W:=fun y:(E×ℝ)=>amplitudeBump y.2
    let U:=fun y:(E×ℝ)=>1-amplitudeBump y.2
    have sw:ContDiff ℝ r W:=amplitudeBump.contDiff.comp contDiff_snd
    have su:ContDiff ℝ r U:=contDiff_const.sub sw
    have tb:base.2∈closedBall (0:ℝ) 3:=by simpa [base,mem_closedBall,dist_zero_right] using near
    have st {g:ℝ→ℝ}(sm:ContDiff ℝ r g)(i)(ir:i≤r):‖iteratedFDeriv ℝ i (fun y:(E×ℝ)=>g y.2) base‖≤‖iteratedFDeriv ℝ i g base.2‖:=by
      simpa only [T,zero_add] using affine_jet_norm ir g sm T t1 0 base
    have bW(i)(ir:i≤r):‖iteratedFDeriv ℝ i W base‖≤D:=(st amplitudeBump.contDiff i ir).trans (dB i ir _ tb)
    have bU(i)(ir:i≤r):‖iteratedFDeriv ℝ i U base‖≤D':=(st (contDiff_const.sub amplitudeBump.contDiff) i ir).trans (dB' i ir _ tb)
    let rr:=fun y:(E×ℝ)=>Fr (off+y)
    have rrS:ContDiff ℝ r rr:=sr.comp (contDiff_const.add contDiff_id)
    have rrB(i)(ir:i≤r):‖iteratedFDeriv ℝ i rr base‖≤H:=by dsimp only [rr];rw [iteratedFDeriv_comp_add_left];exact br i ir _
    have c1:=productJets jr sw (ss.comp vs) base (by linarith : 0≤D) (mul_nonneg lp hp) (fun i ij=>bW i (ij.trans jr)) (fun i ij=>cB i (ij.trans jr))
    have c2:=productJets jr su rrS base (by linarith : 0≤D') hp (fun i ij=>bU i (ij.trans jr)) (fun i ij=>rrB i (ij.trans jr))
    have eq:(fun y:(E×ℝ)=>liftedAmplitude v w f (off+y))=
        fun y=>(W y*(F∘var) y)+(U y*rr y):=by funext y;simp [liftedAmplitude,W,U,F,var,rr,Fr,off,add_assoc]
    have atx:off+base=x:=by ext <;> simp [off,base]
    rw [←atx,←iteratedFDeriv_comp_add_left,eq,iteratedFDeriv_add_apply' (((sw.mul (ss.comp vs)).of_le (by exact_mod_cast jr)).contDiffAt)
        (((su.mul rrS).of_le (by exact_mod_cast jr)).contDiffAt)]
    apply (norm_add_le ..).trans ((add_le_add c1 c2).trans ?_)
    dsimp only [K];nlinarith only [hp]
  · have ev:∀ᶠ y:(E×ℝ) in 𝓝 x, 2<‖y.2‖:=continuousAt_const.eventually_lt continuous_snd.norm.continuousAt (by linarith [not_le.mp near])
    have eq:liftedAmplitude v w f=ᶠ[𝓝 x]Fr:=by
      filter_upwards [ev] with y hy
      have v:amplitudeBump y.2=0:=amplitudeBump.zero_of_le_dist (by simpa [amplitudeBump,dist_zero_right] using hy.le)
      simp [liftedAmplitude,Fr,v]
    have ej:iteratedFDeriv ℝ j (liftedAmplitude v w f) x=iteratedFDeriv ℝ j Fr x:=by
      simpa only [iteratedFDerivWithin_univ] using (eq.filter_mono (nhdsWithin_le_nhds (s:=univ) (a:=x))).iteratedFDerivWithin_eq (𝕜:=ℝ) eq.eq_of_nhds j
    rw [ej]
    exact (br j jr x).trans (le_mul_of_one_le_left hp kp)
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.uniform_amplitude_lift
