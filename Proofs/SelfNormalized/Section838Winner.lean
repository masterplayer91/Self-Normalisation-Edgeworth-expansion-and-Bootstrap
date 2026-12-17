import Wild42Support
noncomputable section
set_option maxHeartbeats 3000000
-- Winning cells and Gaussian translations from OrdinaryWildThreeHalves, lines 12651–13018.
section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace WildWinnerShift
open WildCountSupport.ShiftedInversion
def spatial {k:ℕ} (x y:V k) : ℝ := ∏ j,gaussianPDFReal (x j) 1 (y j)
private theorem spatial_nonneg {k:ℕ} (x y:V k) : 0≤spatial x y :=
  Finset.prod_nonneg (fun _ _=>gaussianPDFReal_nonneg _ _ _)
private theorem integrable_spatial {k:ℕ} (x:V k) : Integrable (spatial x) := by
  exact Integrable.fintype_prod (fun i=>integrable_gaussianPDFReal (x i) 1)

private theorem spatial_formula {k:ℕ} (x y:V k) : spatial x y =
    (Real.sqrt (2*Real.pi))⁻¹^k*Real.exp (-dot (x-y) (x-y)/2) := by
  unfold spatial dot
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_sum,Pi.sub_apply]
  congr 2
  rw [←Finset.sum_neg_distrib,Finset.sum_div];apply Finset.sum_congr rfl;intro i _;ring

private theorem box_formula {k:ℕ} (x:V k) (A:Fin k→Set ℝ) (hA:∀j,MeasurableSet (A j)) :
    (∫ y in univ.pi A,spatial x y) = ∏ j, (gaussianReal (x j) 1).real (A j) := by
  rw [←integral_indicator (MeasurableSet.univ_pi hA)]
  have e (y:V k) : (univ.pi A).indicator (spatial x) y =
      ∏ j,(A j).indicator (gaussianPDFReal (x j) 1) (y j) := by
    classical
    by_cases hy:y∈univ.pi A
    · rw [indicator_of_mem hy];unfold spatial;apply Finset.prod_congr rfl;intro j _
      rw [indicator_of_mem (hy j (mem_univ _))]
    · rw [indicator_of_not_mem hy]
      have bad:∃ j, y j∉A j := by simpa [Set.mem_univ_pi] using hy
      obtain ⟨i,hi⟩:=bad
      symm;exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_not_mem hi _)
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl;intro j hj
  rw [integral_indicator (hA j),measureReal_def,gaussianReal_apply_eq_integral _ (by norm_num),
      ENNReal.toReal_ofReal (integral_nonneg (fun z=>gaussianPDFReal_nonneg _ _ _))]

/-- Exact Lebesgue density of the smoothing law for each observed vector. -/
private theorem actual_noise_density {k:ℕ} (x:V k) :
    (volume :Measure (V k)).withDensity (fun y=>ENNReal.ofReal (spatial x y)) =
      Measure.pi (fun j=>gaussianReal (x j) 1) := by
  symm;apply Measure.pi_eq
  intro A hA
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),
    ←ofReal_integral_eq_lintegral_ofReal (integrable_spatial x).integrableOn
      (ae_of_all _ (spatial_nonneg x)),box_formula x A hA]
  simp only [measureReal_def]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _=>ENNReal.toReal_nonneg)]
  apply Finset.prod_congr rfl;intro i _
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

def likelihood {k:ℕ} (h g:V k) := exp (dot h g-dot h h/2)

private theorem like_meas {k:ℕ} (h:V k) : Measurable (likelihood h) := by
  unfold likelihood dot; fun_prop

/-- Cameron--Martin change of measure for the actual finite Gaussian reference. -/
private theorem normal_translation_density {k:ℕ} (h:V k) :
    (freq k).withDensity (fun g=>ENNReal.ofReal (likelihood h g)) =
       Measure.pi (fun j=>gaussianReal (h j) 1) := by
  have q (y:V k) : -dot (h-y) (h-y)/2 =
      -dot ((0:V k)-y) (0-y)/2+(dot h y-dot h h/2) := by
    unfold dot;simp only [Pi.sub_apply,Pi.zero_apply,zero_sub]
    simp only [neg_div,Finset.sum_div,←Finset.sum_neg_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j _;ring
  have ratio (y:V k) : spatial h y=spatial 0 y*likelihood h y := by
    simp only [spatial_formula,likelihood,q y,exp_add,mul_assoc]
  have m:Measurable (fun y:V k=>ENNReal.ofReal (spatial 0 y)) := by
    unfold spatial;apply Measurable.ennreal_ofReal;apply Finset.measurable_prod
    intro i _;exact (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)
  have base : freq k=volume.withDensity (fun y=>ENNReal.ofReal (spatial (0:V k) y)) :=
    (actual_noise_density 0).symm
  rw [base,←withDensity_mul _ m (like_meas h).ennreal_ofReal,←actual_noise_density h]
  congr 1;funext x;simp only [Pi.mul_apply,ratio]
  symm;exact ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _=>gaussianPDFReal_nonneg _ _ _))

/-- The Gaussian mass of an arbitrary measurable event after translating
the input coordinates is an integral over the original coordinates. -/
theorem translated_mass {k:ℕ} (h:V k) (S:Set (V k)) (hm:MeasurableSet S) :
    (freq k).real {g | h+g∈S} = ∫ g in S,likelihood h g ∂freq k := by
  have mp:MeasurePreserving (fun g:V k=>h+g) (freq k) (Measure.pi fun i=>gaussianReal (h i) 1) :=
    measurePreserving_pi _ _ (fun i=> (show MeasurePreserving (fun y:ℝ=>h i+y) (gaussianReal 0 1)
      (gaussianReal (h i) 1) from ⟨measurable_const.add measurable_id,by simpa using
        (gaussianReal_map_const_add (μ:=0) (v:=1) (h i))⟩))
  change (freq k).real ((fun g=>h+g) ⁻¹' S)=_
  rw [mp.measureReal_preimage hm.nullMeasurableSet,←normal_translation_density,
    measureReal_def,withDensity_apply _ hm]
  symm;exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun g=>show 0≤likelihood h g from exp_nonneg _)
    (like_meas h).aestronglyMeasurable


end WildWinnerShift
end


section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace WildWinnerShift
open OrdinaryWildThreeHalves WildCountSupport.PopulationAssembly WildCountSupport.ShiftedInversion
def winner {p:ℕ} (y:Vec p) (j:Fin p):Prop:=(∀l,y l≤y j) ∧ ∀l,l<j→y l<y j

private theorem has_winner {p:ℕ} [NeZero p] (y:Vec p):∃j,winner y j:=by
  classical
  let m:=Finset.univ.sup' Finset.univ_nonempty y
  let S:=Finset.univ.filter (fun j=>y j=m)
  obtain ⟨a,ha,hm⟩:=Finset.exists_mem_eq_sup' Finset.univ_nonempty y
  have sn:S.Nonempty:=⟨a,Finset.mem_filter.mpr ⟨ha,hm.symm⟩⟩
  let j:=S.min' sn
  have h:= (Finset.mem_filter.mp (S.min'_mem sn)).2
  have up(l:Fin p): y l ≤ m:=Finset.le_sup' y (Finset.mem_univ l)
  refine ⟨j,fun l=>(up l).trans_eq h.symm,?_⟩
  intro l lt
  have neq:y l≠m:=by
    intro same
    exact (not_le_of_gt lt) (S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩))
  exact (lt_of_le_of_ne (up l) neq).trans_eq h.symm

def winnerStrip {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (j:Fin p) (u v:ℝ):Set (Vec p):=
 {g| winner (correlatedObservation A g) j ∧ u<correlatedObservation A g j ∧ correlatedObservation A g j≤v}

private theorem obs_meas {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (j:Fin p):
    Measurable (fun g=>correlatedObservation A g j):=by unfold correlatedObservation;fun_prop

private theorem strip_meas {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (j:Fin p) (u v:ℝ):
    MeasurableSet (winnerStrip A j u v):=by
  let X:=correlatedObservation A
  have win:MeasurableSet {g|winner (X g) j}:=by
    have repr:{g|winner (X g) j}=(⋂l,{g|X g l≤X g j})∩(⋂l:Fin p,⋂ (_:l<j),{g|X g l<X g j}):=by ext;simp [winner]
    rw [repr]
    exact (MeasurableSet.iInter fun l=>measurableSet_le (obs_meas A l) (obs_meas A j)).inter
      (MeasurableSet.iInter fun l=>MeasurableSet.iInter fun _=>measurableSet_lt (obs_meas A l) (obs_meas A j))
  exact win.inter ((measurableSet_lt measurable_const (obs_meas A j)).inter
    (measurableSet_le (obs_meas A j) measurable_const))

theorem gaussian_winner_partition {p:ℕ} [NeZero p] (A:Matrix (Fin p) (Fin p) ℝ) {u v:ℝ} (uv:u≤v):
    gaussianMaxCDF A v-gaussianMaxCDF A u=∑j,(standardArray p).real (winnerStrip A j u v):=by
  classical
  let X:=correlatedObservation A
  let S:=fun s:ℝ=>{g|∀j,X g j≤s}
  have sm(s):MeasurableSet (S s):=by
    have e:S s=⋂j,{g|X g j≤s}:=by ext;simp [S]
    rw [e];exact MeasurableSet.iInter fun j=>measurableSet_le (obs_meas A j) measurable_const
  have eqn:S v\S u=⋃j,winnerStrip A j u v:=by
    ext g;constructor
    · rintro ⟨gd,gu⟩
      obtain ⟨j,win⟩:=has_winner (X g)
      exact mem_iUnion.mpr ⟨j,win,lt_of_not_ge (fun h=>gu (fun l=>(win.1 l).trans h)),gd j⟩
    · intro hg
      obtain ⟨j,win,lo,hi⟩:=mem_iUnion.mp hg
      exact ⟨fun l=>(win.1 l).trans hi,fun h=>(not_le_of_gt lo) (h j)⟩
  let μ:=standardArray p
  letI : IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  change μ.real (S v)-μ.real (S u)=_
  rw [←measureReal_diff (show S u⊆S v from fun g hg l=>(hg l).trans uv) (sm u),eqn]
  apply measureReal_iUnion_fintype _ (fun j=>strip_meas A j u v)
  intro j l ne
  apply Set.disjoint_left.mpr
  rintro g ⟨wj,_⟩ ⟨wl,_⟩
  rcases lt_or_gt_of_ne ne with less|more
  · exact (not_le_of_gt (wl.2 j less)) (wj.1 l)
  · exact (not_le_of_gt (wj.2 l more)) (wl.1 j)

private theorem projection_shift {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (j l:Fin p)
    (g:Vec p) (h:ℝ):
    correlatedObservation A ((fun i=>h*A j i)+g) l =
    correlatedObservation A g l+h*(∑i,A l i*A j i):=by
  simp only [correlatedObservation,Pi.add_apply,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  rw [add_comm]; congr 1
  apply Finset.sum_congr rfl;intro i _;ring

theorem winner_strip_translate {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ)
    (diag:∀j,(∑i,A j i*A j i)=1) (j:Fin p) {u v h:ℝ} (hn:0≤h):
    (standardArray p).real (winnerStrip A j u v) ≤exp (h*(v+h)-h^2/2)*
     (standardArray p).real (winnerStrip A j (u+h) (v+h)):=by
  let T:=winnerStrip A j (u+h) (v+h)
  let b:Vec p:=fun i=>h*A j i
  have rho(l:Fin p):(∑i,A l i*A j i)≤1:=by
    have f:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>sq_nonneg (A l i-A j i))
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib] at f
    have e(i:Fin p):2*A l i*A j i=2*(A l i*A j i):=by ring
    simp only [e,←Finset.mul_sum] at f
    have d(k:Fin p):(∑i,A k i^2)=1:=by simpa only [sq] using diag k
    linarith only [d l,d j,f]
  have shifts(g:Vec p)(l:Fin p):correlatedObservation A (b+g) l≤correlatedObservation A g l+h:=by
    rw [projection_shift];exact add_le_add_left (mul_le_of_le_one_right hn (rho l)) _
  have exactj(g:Vec p):correlatedObservation A (b+g) j=correlatedObservation A g j+h:=by
    rw [projection_shift,diag,mul_one]
  have subset:winnerStrip A j u v ⊆{g|b+g∈T}:=by
    rintro g ⟨win,lo,hi⟩
    change winner (correlatedObservation A (b+g)) j ∧ _ ∧ _
    refine ⟨⟨fun l=>(shifts g l).trans ((add_le_add_right (win.1 l) h).trans_eq (exactj g).symm),
        fun l lt=>(shifts g l).trans_lt ((add_lt_add_right (win.2 l lt) h).trans_eq (exactj g).symm)⟩,?_,?_⟩
    · rw [exactj];linarith
    · rw [exactj];linarith
  let c:=exp (h*(v+h)-h^2/2)
  have factor(g:Vec p):likelihood b g=exp (h*correlatedObservation A g j-h^2/2):=by
    have e:dot b g=h*correlatedObservation A g j:=by
      unfold dot correlatedObservation;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;dsimp only [b];ring
    have f:dot b b=h^2*∑i,A j i*A j i:=by
      unfold dot;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;dsimp only [b];ring
    rw [likelihood,e,f,diag,mul_one]
  have point(g:Vec p)(hg:g∈T):likelihood b g≤c:=by
    rw [factor];apply exp_le_exp.mpr;exact sub_le_sub_right (mul_le_mul_of_nonneg_left hg.2.2 hn) _
  have tm:=strip_meas A j (u+h) (v+h)
  have li:IntegrableOn (likelihood b) T (freq p):=by
    apply (integrable_const c).mono' (show Measurable (likelihood b) by unfold likelihood dot;fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=freq p) tm] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (show 0<likelihood b x from exp_pos _)];exact point x hx
  apply (measureReal_mono (μ:=freq p) subset).trans
  rw [translated_mass b T tm]
  apply (setIntegral_mono_on li (integrable_const _).integrableOn tm point).trans_eq
  rw [setIntegral_const,smul_eq_mul,mul_comm];rfl

theorem gaussian_strip_translate {p:ℕ} [NeZero p] (A:Matrix (Fin p) (Fin p) ℝ)
    (diag:∀j,(∑i,A j i*A j i)=1) {u v h:ℝ} (uv:u≤v) (hn:0≤h):
    gaussianMaxCDF A v-gaussianMaxCDF A u≤exp (h*(v+h)-h^2/2)*
      (gaussianMaxCDF A (v+h)-gaussianMaxCDF A (u+h)):=by
  rw [gaussian_winner_partition A uv,gaussian_winner_partition A (add_le_add_right uv h),Finset.mul_sum]
  exact Finset.sum_le_sum fun j _=>winner_strip_translate A diag j hn
end WildWinnerShift
end


section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace WildWinnerShift
open OrdinaryWildThreeHalves WildCountSupport.PopulationAssembly WildCountSupport.ShiftedInversion


/-- Increments of the actual Gaussian maximum. The lower slope is obtained by
translating its winning cells in their own unit-normal directions. No bound on
a derivative of a multivariate Gaussian distribution is assumed. -/
theorem gaussian_secant_lower {p:ℕ} [NeZero p] (A:Matrix (Fin p) (Fin p) ℝ)
    (diag:∀j,(∑i,A j i*A j i)=1) {q s t:ℝ} (qs:q≤s) (st:s≤t):
    (t-s)*(gaussianMaxCDF A s-gaussianMaxCDF A q)≤
    (t-q)*exp ((t-q)*max 0 t)*(gaussianMaxCDF A t-gaussianMaxCDF A s):=by
  let F:=gaussianMaxCDF A
  let h:=t-s
  let E:=exp ((t-q)*max 0 t)
  let Z:=E*(F t-F s)
  have dn:0≤F t-F s:=sub_nonneg.mpr (maxcdf_monotone A st)
  rcases st.eq_or_lt with eq|lt
  · subst t;simp
  have hp:0<h:=sub_pos.mpr lt
  let N:=Nat.ceil ((s-q)/h)
  have lowN:(s-q)≤N*h:=(div_le_iff₀ hp).mp (Nat.le_ceil _)
  have upperN:(N:ℝ)*h≤t-q:=by
    have z:=mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr qs) hp.le)) hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at z
    dsimp only [N];dsimp only [h] at z;linarith
  let w:=fun m:ℕ=>s-(m:ℝ)*h
  have each(i:ℕ)(hi:i<N):F (w i)-F (w (i+1))≤Z:=by
    let b:=((i:ℝ)+1)*h
    have bn:0≤b:=by dsimp only [b];positivity
    have bu:b≤t-q:=(mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1≤N by omega): (i:ℝ)+1≤N) hp.le).trans upperN
    have l:w (i+1)+b=s:=by dsimp only [w,b];push_cast;ring
    have u:w i+b=t:=by dsimp only [w,b,h];ring
    have ord:w (i+1)≤w i:=by dsimp only [w];push_cast;nlinarith only [hp.le]
    have bnd:=gaussian_strip_translate A diag (h:=b) ord bn
    rw [u,l] at bnd
    have cap:b*t-b^2/2≤(t-q)*max 0 t:=by
      have hb2:=mul_le_mul_of_nonneg_left (le_max_right 0 t) bn
      have hb3:=mul_le_mul_of_nonneg_right bu (le_max_left 0 t)
      linarith only [hb2,hb3,sq_nonneg b]
    exact bnd.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr cap) dn)
  have cumulative(m:ℕ)(hm:m≤N):F s-F (w m)≤(m:ℝ)*Z:=by
    induction m with
    | zero=>simp [w]
    | succ m ih=>
      have k:=each m (by omega)
      have i:=ih (by omega)
      push_cast;linarith only [i,k]
  have toQ:w N≤q:=by dsimp only [w];linarith only [lowN]
  have hsum: F s-F q≤(N:ℝ)*Z:=(sub_le_sub_left (maxcdf_monotone A toQ) _).trans (cumulative N (le_refl _))
  have zn:0≤Z:=mul_nonneg (exp_nonneg _) dn
  calc (t-s)*(gaussianMaxCDF A s-gaussianMaxCDF A q) ≤ h*((N:ℝ)*Z):=mul_le_mul_of_nonneg_left hsum hp.le
       _ = (N*h)*Z:=by ring
       _ ≤ (t-q)*Z:=mul_le_mul_of_nonneg_right upperN zn
       _ = _:=by simp only [Z,E,F];ring

end WildWinnerShift
end


section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace WildWinnerShift
open OrdinaryWildThreeHalves WildCountSupport.PopulationAssembly WildCountSupport.ShiftedInversion

private theorem mean_gaussian_integral (m:ℝ) (S:Set ℝ):
    (gaussianReal m 1).real S = ∫z in S, gaussianPDFReal m 1 z:=by
  unfold Measure.real
  rw [gaussianReal_apply_eq_integral _ (by norm_num : (1:ℝ≥0)≠0)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun x=>gaussianPDFReal_nonneg _ _ _)

theorem tail_ratio_squared {s t:ℝ} (st:s≤t):
    exp ((t^2-s^2)/2)*normalTail t≤normalTail s:=by
  let m:=s-t
  have mp:(gaussianReal 0 1).map (fun x:ℝ=>x+m)=gaussianReal m 1:=by
    simpa using (gaussianReal_map_add_const (μ:=0) (v:=1) m)
  have shift:(gaussianReal m 1).real (Ioi s)=normalTail t:=by
    rw [←mp,map_measureReal_apply (show Measurable (fun x:ℝ=>x+m) by fun_prop) measurableSet_Ioi]
    congr 1;ext x;change s<x+(s-t) ↔ t<x;constructor <;> intro z <;> linarith
  rw [←shift,normalTail,mean_gaussian_integral,mean_gaussian_integral,←integral_const_mul]
  apply setIntegral_mono_on ((integrable_gaussianPDFReal m 1).const_mul _).integrableOn (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioi
  intro x hx
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
  rw [mul_left_comm,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  dsimp only [m]
  change s<x at hx
  nlinarith only [mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr hx.le)]

theorem gaussian_max_marginal_tail {p:ℕ} [NeZero p] (A:Matrix (Fin p) (Fin p) ℝ)
    (diag:∀j,(∑i,A j i*A j i)=1) (s:ℝ):
    gaussianMaxCDF A s≤(gaussianReal 0 1).real (Iic s) ∧
    1-gaussianMaxCDF A s≤(p:ℝ)*normalTail s:=by
  let X:=correlatedObservation A
  let μ:=standardArray p
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have xm(j):Measurable (fun g=>X g j):=by unfold X correlatedObservation;fun_prop
  have marg(j:Fin p):μ.map (fun g=>X g j)=gaussianReal 0 1:=by
    have z:=WildCountSupport.ProjectedSandwich.factorLaw_marginal A (fun i=>by simpa only [Matrix.mul_apply,Matrix.transpose_apply] using diag i) j
    rw [WildCountSupport.ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply j)
       (show Measurable A.mulVec by unfold Matrix.mulVec dotProduct;fun_prop)] at z
    exact z
  have single(j:Fin p)(S:Set ℝ)(h:MeasurableSet S):
      μ.real {g|X g j∈S}=(gaussianReal 0 1).real S:=by
    rw [←marg j,map_measureReal_apply (xm j) h];rfl
  let E: Set (Vec p):={g|∀j,X g j≤s}
  have repr:E=⋂j,{g|X g j≤s}:=by ext;simp [E]
  have em:MeasurableSet E:=repr ▸ MeasurableSet.iInter fun j=>measurableSet_le (xm j) measurable_const
  constructor
  · exact (measureReal_mono (μ:=μ) (s₁:=E) (s₂:={g|X g (0:Fin p)∈Iic s}) (fun g h=>h 0)).trans_eq (single 0 _ measurableSet_Iic)
  · have eq:Eᶜ=⋃j,{g|X g j∈Ioi s}:=by ext;simp [E]
    change 1-μ.real E≤_
    rw [←measureReal_univ_eq_one (μ:=μ),←measureReal_compl em,eq]
    apply (measureReal_iUnion_fintype_le _).trans_eq
    simp_rw [single _ (Ioi s) measurableSet_Ioi];simp [normalTail]

/-- Finite width and likelihood budget for two central thresholds. -/
theorem square_gap_window {q t H B:ℝ} (qt:q≤t) (Bl:-B≤q) (Bn:0≤B) (Hn:0≤H) (gap:t^2-q^2≤H):
    (t-q)*(1+max 0 t)≤H+(1+B)*(H+2*B+1):=by
  have wn:=sub_nonneg.mpr qt
  have sq:(t-q)^2≤H+2*B*(t-q):=by nlinarith only [gap,mul_nonneg (show 0≤B+q by linarith) wn]
  have w:t-q≤H+2*B+1:=by
    by_contra! z
    have a:1≤t-q:=by linarith
    have b:(H+1)*(t-q)≤(t-q-2*B)*(t-q):=
      mul_le_mul_of_nonneg_right (by linarith) wn
    nlinarith only [a,z,sq,b,mul_le_mul_of_nonneg_left a Hn]
  have u:(t-q)*max 0 t≤H+B*(t-q):=by
    rcases le_total t 0 with tn|tp
    · rw [max_eq_left tn,mul_zero];positivity
    · rw [max_eq_right tp];nlinarith only [gap,mul_nonneg (show 0≤B+q by linarith) wn]
  nlinarith only [u,mul_le_mul_of_nonneg_left w (show 0≤1+B by linarith)]
end WildWinnerShift
end
end
