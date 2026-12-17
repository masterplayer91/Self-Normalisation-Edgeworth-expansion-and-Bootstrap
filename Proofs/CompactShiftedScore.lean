import CompactPhysicalDensity
import RowExperiment
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal FourierTransform
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary ShapeInverse BootstrapInterpolation
theorem translated_density_mass {p:ℕ}(P:Measure (EV p))(c:ℝ)(cp:0<c)
    (d:EV p→ℝ)(id:∀A:Set (EV p),MeasurableSet A→(P.map (fun y=>c • y)).real A=∫z in A,d z)
    (A:Set (EV p))(am:MeasurableSet A)(x:EV p):
    P.real {y|x+y∈A}=shiftIntegral {u|c⁻¹ • u∈A} d (-(c • x)):=by
  let U:={u:EV p|c⁻¹ • u∈A}
  have um:MeasurableSet U:=(by fun_prop:Measurable (fun z:EV p=>c⁻¹ • z)) am
  let B:={u:EV p|c • x+u∈U}
  have bm:MeasurableSet B:=(measurable_const.add measurable_id) um
  have prob:=id B bm
  rw [measureReal_def,Measure.map_apply (by fun_prop:Measurable (fun y:EV p=>c • y)) bm] at prob
  have eqn:(fun y:EV p=>c • y) ⁻¹' B={y|x+y∈A}:=by
    ext y;change c⁻¹ • (c • x+c • y)∈A ↔ x+y∈A;rw [←smul_add,smul_smul,inv_mul_cancel₀ cp.ne',one_smul]
  rw [eqn] at prob;apply prob.trans
  unfold shiftIntegral;rw [←integral_indicator bm,←integral_indicator um]
  rw [←integral_add_right_eq_self (B.indicator d) (-(c • x))]
  apply integral_congr_ae;filter_upwards with z
  have e:z+ -(c • x)∈B↔z∈U:=by change c • x+(z+ -(c • x))∈U ↔ z∈U;rw [show c • x+(z+ -(c • x))=z by abel]
  by_cases hz:z∈U
  · simp [hz,e.mpr hz,U] at * <;> rfl
  · rw [Set.indicator_of_not_mem (mt e.mp hz),Set.indicator_of_not_mem hz]

/-- C^r norm of the actual translated probability of any Borel set; the constant is
uniform over the set, normalized sample size and admissible bounded row laws. -/
theorem compact_shifted_score {p:ℕ}[NeZero p](r G:ℕ)(pg:p+1<G){b ρ α B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(Bp:0<B):
    ∃K:ℝ, 0≤K ∧ ∀(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→h≤1→(∀i,α≤(m i:ℝ)*h^2)→(∀i,(m i:ℝ)*h^2≤1)→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀u:EV p,b≤‖u‖→‖u‖≤2*b→‖charFun μ u‖≤ρ)→
      let ν:=fun i=>addNoise (groupLaw μ (m i) h) (compactNoise p) (4*Real.pi*h/b)
      let P:=sumGroups ν
      ∀A:Set (EV p),MeasurableSet A→
      let H:=fun x=>P.real {y|x+y∈A}
      ContDiff ℝ r H ∧ ∀j≤r,∀x,‖iteratedFDeriv ℝ j H x‖≤K:=by
  choose U up pos0 using fun j=>compact_block_jets (p:=p) j 0 G (by omega) bp rp rr ap Bp
  choose V vp posK using fun j=>compact_block_jets (p:=p) j (p+1) G pg bp rp rr ap Bp
  choose L l1 using fun j=>compact_block_L1 (p:=p) j G pg bp rp rr ap Bp
  let K:=∑j∈range (r+1),|L j|
  refine ⟨K,sum_nonneg (fun j _=>abs_nonneg _),?_⟩
  intro m μ _ h hp h1 lo hi supp cent gap ν P A am H
  letI(i:Fin G):IsProbabilityMeasure (groupLaw μ (m i) h):=groupProbability _ _ _
  letI(i:Fin G):IsProbabilityMeasure (ν i):=inferInstanceAs (IsProbabilityMeasure (addNoise (groupLaw μ (m i) h) (compactNoise p) (4*Real.pi*h/b)))
  letI:IsProbabilityMeasure P:=sumGroupsProb _
  let c:=(2*Real.pi)⁻¹
  have cp:0<c:=by dsimp [c];positivity
  have c1:c≤1:=by dsimp [c];rw [inv_le_one₀ (by positivity)];linarith [Real.two_le_pi]
  let f:=𝓕 (fun t:EV p=>∏i,charFun (ν i) t)
  let d:=fun x:EV p=>(f x).re
  have ID:charFun P=fun t=>∏i,charFun (ν i) t:=funext (sumGroups_char ν)
  have fs:ContDiff ℝ (r+1:ℕ) f:=(l1 (r+1) m μ hp h1 lo hi supp cent gap).2.1
  have ds:ContDiff ℝ (r+1:ℕ) d:=Complex.reCLM.contDiff.comp fs
  have ic:Integrable (charFun P):=by rw [ID];exact (l1 0 m μ hp h1 lo hi supp cent gap).1
  have po(x):0≤d x ∧ f x=(d x:ℂ):=by have t:=positive_inverse P ic x;rw [ID] at t;exact t
  have ig:Integrable (fun x=>‖f x‖):=by simpa only [norm_iteratedFDeriv_zero] using (l1 0 m μ hp h1 lo hi supp cent gap).2.2.1
  have dd:Integrable d:=ig.mono' ds.continuous.aestronglyMeasurable (ae_of_all _ fun x=>by rw [Real.norm_eq_abs];exact Complex.abs_re_le_norm _)
  have imp:=inverse_law P d ds.continuous.measurable (fun x=>(po x).1) dd ic (fun x=>by rw [ID];exact (po x).2)
  have eqmass(B:Set (EV p))(bm:MeasurableSet B):(P.map (fun y=>c • y)).real B=∫x in B,d x:=EmpiricalOrdinary.RealDensitySet _ _ _ (fun x=>(po x).1) dd imp B bm
  let T:=(-c) • ContinuousLinearMap.id ℝ (EV p)
  have tb:‖T‖≤1:=T.opNorm_le_bound zero_le_one (fun x=>by
    change ‖(-c) • x‖≤_;rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos cp];exact mul_le_mul_of_nonneg_right c1 (norm_nonneg _))
  let Z:={u:EV p|c⁻¹ • u∈A}
  have he:H=fun x=>shiftIntegral Z d (0+T x):=by
    funext x;simpa [Z,T] using translated_density_mass P c cp d eqmass A am x
  let W:=fun j=>(2:ℝ)^(p+1)*max (U j) (V j)
  have wp(j):0≤W j:=mul_nonneg (by positivity) ((up j).trans (le_max_left _ _))
  have decay(j)(jr:j≤r+1)(z):(1+‖z‖)^(p+1)*‖iteratedFDeriv ℝ j d z‖≤W j:=by
    have low:=pos0 j m μ hp h1 lo hi supp cent gap z; simp only [pow_zero,one_mul] at low
    have hiK:=posK j m μ hp h1 lo hi supp cent gap z
    have ab:‖iteratedFDeriv ℝ j d z‖≤W j*ShapeInverse.decay (p+1) z:=(real_jet_bound fs jr z).trans (two_powers (p+1) z _ (norm_nonneg _) low hiK)
    rw [ShapeInverse.decay,←div_eq_mul_inv,le_div_iff₀ (by positivity)] at ab
    simpa only [mul_comm] using ab
  have prop:=shift_all (Nat.lt_succ_self p) Z ds W (fun j _=>wp j) decay
  rw [he];refine ⟨prop.1.comp (contDiff_const.add T.contDiff),?_⟩
  intro j jr x
  apply (affine_jet_norm jr _ prop.1 T tb 0 x).trans
  have sj:ContDiff ℝ (j+1:ℕ) d:=ds.of_le (by exact_mod_cast Nat.succ_le_succ jr)
  have iL:=l1 j m μ hp h1 lo hi supp cent gap
  have pb(z):‖iteratedFDeriv ℝ j d z‖≤‖iteratedFDeriv ℝ j f z‖:=real_jet_bound fs (jr.trans (Nat.le_succ r)) z
  have dsj:ContDiff ℝ j d:=sj.of_le (by exact_mod_cast Nat.le_succ j)
  have id':Integrable (fun z=>‖iteratedFDeriv ℝ j d z‖):=iL.2.2.1.mono' (dsj.continuous_iteratedFDeriv (by simp)).norm.aestronglyMeasurable (ae_of_all _ fun z=>by simpa using pb z)
  exact (shift_norm (Nat.lt_succ_self p) Z sj W (fun i _=>wp i) (fun i hi=>decay i (hi.trans (Nat.succ_le_succ jr))) _).trans
     ((integral_mono id' iL.2.2.1 pb).trans (iL.2.2.2.trans ((le_abs_self _).trans (single_le_sum (s:=range (r+1)) (fun i _=>abs_nonneg (L i)) (mem_range.mpr (by omega))))))
end SelfNormalized.OrdinaryCLT
