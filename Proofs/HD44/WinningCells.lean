import HD44.Translation
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Winner
open Set
def correlatedObservation {n p} (A : Fin p → V n) (x : V n) (j : Fin p) :=
  ∑ i,A j i*x i
def gaussianMaxCDF {n p} (A : Fin p → V n) (t : ℝ) :=
  (stdPi (Fin n)).real {z|∀j,correlatedObservation A z j ≤ t}
theorem maxcdf_monotone {n p} (A : Fin p → V n) : Monotone (gaussianMaxCDF A) :=
  fun _ _ h => measureReal_mono fun z hz j => (hz j).trans h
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

def winnerStrip {p n:ℕ} (A:Fin p → V n) (j:Fin p) (u v:ℝ):Set (Vec n):=
 {g| winner (correlatedObservation A g) j ∧ u<correlatedObservation A g j ∧ correlatedObservation A g j≤v}

private theorem obs_meas {p n:ℕ} (A:Fin p → V n) (j:Fin p):
    Measurable (fun g=>correlatedObservation A g j):=by unfold correlatedObservation;fun_prop

private theorem strip_meas {p n:ℕ} (A:Fin p → V n) (j:Fin p) (u v:ℝ):
    MeasurableSet (winnerStrip A j u v):=by
  let X:=correlatedObservation A
  have win:MeasurableSet {g|winner (X g) j}:=by
    have repr:{g|winner (X g) j}=(⋂l,{g|X g l≤X g j})∩(⋂l:Fin p,⋂ (_:l<j),{g|X g l<X g j}):=by ext;simp [winner]
    rw [repr]
    exact (MeasurableSet.iInter fun l=>measurableSet_le (obs_meas A l) (obs_meas A j)).inter
      (MeasurableSet.iInter fun l=>MeasurableSet.iInter fun _=>measurableSet_lt (obs_meas A l) (obs_meas A j))
  exact win.inter ((measurableSet_lt measurable_const (obs_meas A j)).inter
    (measurableSet_le (obs_meas A j) measurable_const))

theorem gaussian_winner_partition {p n:ℕ} [NeZero p] (A:Fin p → V n) {u v:ℝ} (uv:u≤v):
    gaussianMaxCDF A v-gaussianMaxCDF A u=∑j,(stdPi (Fin n)).real (winnerStrip A j u v):=by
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
  let μ:=stdPi (Fin n)
  letI : IsProbabilityMeasure μ := by unfold μ;infer_instance
  change μ.real (S v)-μ.real (S u)=_
  rw [←measureReal_diff (show S u⊆S v from fun g hg l=>(hg l).trans uv) (sm u),eqn]
  apply measureReal_iUnion_fintype _ (fun j=>strip_meas A j u v)
  intro j l ne
  apply Set.disjoint_left.mpr
  rintro g ⟨wj,_⟩ ⟨wl,_⟩
  rcases lt_or_gt_of_ne ne with less|more
  · exact (not_le_of_gt (wl.2 j less)) (wj.1 l)
  · exact (not_le_of_gt (wj.2 l more)) (wl.1 j)

private theorem projection_shift {p n:ℕ} (A:Fin p → V n) (j l:Fin p)
    (g:Vec n) (h:ℝ):
    correlatedObservation A ((fun i=>h*A j i)+g) l =
    correlatedObservation A g l+h*(∑i,A l i*A j i):=by
  simp only [correlatedObservation,Pi.add_apply,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  rw [add_comm]; congr 1
  apply Finset.sum_congr rfl;intro i _;ring

theorem winner_strip_translate {p n:ℕ} (A:Fin p → V n)
    (diag:∀j,(∑i,A j i*A j i)=1) (j:Fin p) {u v h:ℝ} (hn:0≤h):
    (stdPi (Fin n)).real (winnerStrip A j u v) ≤exp (h*(v+h)-h^2/2)*
     (stdPi (Fin n)).real (winnerStrip A j (u+h) (v+h)):=by
  let T:=winnerStrip A j (u+h) (v+h)
  let b:Vec n:=fun i=>h*A j i
  have rho(l:Fin p):(∑i,A l i*A j i)≤1:=by
    have f:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>sq_nonneg (A l i-A j i))
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib] at f
    have e(i:Fin n):2*A l i*A j i=2*(A l i*A j i):=by ring
    simp only [e,←Finset.mul_sum] at f
    have d(k:Fin p):(∑i,A k i^2)=1:=by simpa only [sq] using diag k
    linarith only [d l,d j,f]
  have shifts(g:Vec n)(l:Fin p):correlatedObservation A (b+g) l≤correlatedObservation A g l+h:=by
    rw [projection_shift];exact add_le_add_left (mul_le_of_le_one_right hn (rho l)) _
  have exactj(g:Vec n):correlatedObservation A (b+g) j=correlatedObservation A g j+h:=by
    rw [projection_shift,diag,mul_one]
  have subset:winnerStrip A j u v ⊆{g|b+g∈T}:=by
    rintro g ⟨win,lo,hi⟩
    change winner (correlatedObservation A (b+g)) j ∧ _ ∧ _
    refine ⟨⟨fun l=>(shifts g l).trans ((add_le_add_right (win.1 l) h).trans_eq (exactj g).symm),
        fun l lt=>(shifts g l).trans_lt ((add_lt_add_right (win.2 l lt) h).trans_eq (exactj g).symm)⟩,?_,?_⟩
    · rw [exactj];linarith
    · rw [exactj];linarith
  let c:=exp (h*(v+h)-h^2/2)
  have factor(g:Vec n):likelihood b g=exp (h*correlatedObservation A g j-h^2/2):=by
    have e:dot b g=h*correlatedObservation A g j:=by
      unfold dot correlatedObservation;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;dsimp only [b];ring
    have f:dot b b=h^2*∑i,A j i*A j i:=by
      unfold dot;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;dsimp only [b];ring
    rw [likelihood,e,f,diag,mul_one]
  have point(g:Vec n)(hg:g∈T):likelihood b g≤c:=by
    rw [factor];apply exp_le_exp.mpr;exact sub_le_sub_right (mul_le_mul_of_nonneg_left hg.2.2 hn) _
  have tm:=strip_meas A j (u+h) (v+h)
  have li:IntegrableOn (likelihood b) T (freq n):=by
    apply (integrable_const c).mono' (show Measurable (likelihood b) by unfold likelihood dot;fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=freq n) tm] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (show 0<likelihood b x from exp_pos _)];exact point x hx
  apply (measureReal_mono (μ:=freq n) subset).trans
  rw [translated_mass b T tm]
  apply (setIntegral_mono_on li (integrable_const _).integrableOn tm point).trans_eq
  rw [setIntegral_const,smul_eq_mul,mul_comm]

theorem gaussian_strip_translate {p n:ℕ} [NeZero p] (A:Fin p → V n)
    (diag:∀j,(∑i,A j i*A j i)=1) {u v h:ℝ} (uv:u≤v) (hn:0≤h):
    gaussianMaxCDF A v-gaussianMaxCDF A u≤exp (h*(v+h)-h^2/2)*
      (gaussianMaxCDF A (v+h)-gaussianMaxCDF A (u+h)):=by
  rw [gaussian_winner_partition A uv,gaussian_winner_partition A (add_le_add_right uv h),Finset.mul_sum]
  exact Finset.sum_le_sum fun j _=>winner_strip_translate A diag j hn

/-- Increments of the actual Gaussian maximum. The lower slope is obtained by
translating its winning cells in their own unit-normal directions. No bound on
a derivative of a multivariate Gaussian distribution is assumed. -/
theorem gaussian_secant_lower {p n:ℕ} [NeZero p] (A:Fin p → V n)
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


end Winner
end HD44.Six
