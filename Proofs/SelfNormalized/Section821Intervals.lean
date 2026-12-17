import SelfNormalized.Section821MovedWidth
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

def shift (n:ℕ) (f:Vec p→ℝ) (x:Rows m p):=√(logSize n p)*(∑i,f (x i))/n

def adjusted (n:ℕ) (b:ℝ) (j:Fin p) (f:Vec p→ℝ) (x:Rows m p):=
  tangentHalf n b j x + shift n f x

theorem adjusted_meas (n:ℕ) (b:ℝ) (j:Fin p) (fm:Measurable f):
    Measurable (adjusted (m:=m) n b j f):=by
  unfold adjusted tangentHalf tangentValue shift;fun_prop

def Strip (L u ρ A C:ℝ):Prop:=
  ∀{Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {m n p:ℕ} [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) (j:Fin p)
    (g:Vec p→ℝ) (gm:Measurable g) (cap:∀x,|g x|≤L),projectedGap P 1 u ρ→
    n≤3*m→m≤n→∀(r:Vec p→ℝ),Score P r A →∀(b:ℝ) (z w:Ω→ℝ), Measurable z→Measurable w→Integrable w μ→(∀x,0≤w x)→
    let Q:=rowTilt P g gm cap
    (μ.prod (sample Q m)).real {a| |adjusted n b j r a.2-z a.1|≤w a.1}≤
       C*((∫x,w x ∂μ)+mesh n p A ρ u)

theorem intervals (an:0≤A) (ln:0≤L) (up:0<u) (r0:0≤ρ) (r1:ρ<1):
    ∃ C:ℝ, 0<C ∧ Strip L u ρ A C:=by
  have cu:0<cushion ρ:=by unfold cushion;linarith
  have rc:ρ+cushion ρ<1:=by unfold cushion;linarith
  let σ:=1-exp (-2*L)*(1-(ρ+cushion ρ))/2
  have sn:0≤σ:=by
    have ee:exp (-2*L)≤1:=exp_le_one_iff.mpr (by linarith)
    have h:=mul_le_of_le_one_right (exp_nonneg (-2*L)) (show 1-(ρ+cushion ρ)≤1 by linarith)
    dsimp only [σ];linarith
  have su:σ<1:=sub_lt_self _ (div_pos (mul_pos (exp_pos _) (sub_pos.mpr rc)) (by norm_num))
  obtain ⟨C,cp,strip⟩:=SelfNormalized.ShortBand.short_half_strip.{0} up sn su
  refine ⟨max C 1,lt_max_of_lt_right zero_lt_one,?_⟩
  intro Ω _ μ _ m n p _ _ P j g gm cap gap bal sm r sc b z w cm wm wi wn Q
  have wp:0≤∫x,w x ∂μ:=integral_nonneg wn
  have kn:3≤weight A ρ u:=weight_ge an r1
  have kp:0<weight A ρ u:=by linarith
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have nh:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have ep:0<mesh n p A ρ u:=by unfold mesh;positivity
  by_cases bad:¬mesh n p A ρ u ≤ 1
  ·
    exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (le_max_right ..)
      ((le_of_not_ge bad).trans (le_add_of_nonneg_left wp)))
  have fine:=not_not.mp bad
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C 1) (add_nonneg wp ep.le))
  have hn:0<n:=Nat.pos_of_ne_zero (NeZero.ne _)
  have hm:0<m:=by omega
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  have cb:(n:ℝ)≤3*(m:ℝ):=by exact_mod_cast bal
  let τ:=sample Q m
  let Y:=adjusted (m:=m) n b j r
  let ε:=mesh n p A ρ u
  let v:=√(logSize n p)/√n
  let f:=fun x:Vec p=>tangentValue b (x j)+v*r x
  let h:ℝ:=1/sqrt n
  let R:=cushion ρ/(v*(1+A))
  have vp:0<v:=by unfold v;positivity
  have fm:Measurable f:=by have:=sc.meas;unfold f tangentValue;fun_prop
  have scale:1/2≤h*sqrt m:=by
    rw [show h*sqrt m=sqrt m/sqrt n by dsimp [h];ring]
    apply (le_div_iff₀ (by positivity)).mpr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt np.le,sq_sqrt mp.le];linarith
  obtain ⟨lo,ok⟩:=band an r1 up bal sm fine
  have cf(t:ℝ)(ht:u≤|t|)(tr:|t|≤R):
      ‖SelfNormalized.Cramer.phi (Q:Measure (Vec p)) (fun y=>t*f y)‖≤σ:=by
    apply phase_tilt P (add_nonneg r0 cu.le) g gm cap _ (measurable_const.mul fm)
    apply perturb_gap sc gap up j b t v ht
    rw [abs_of_pos vp]
    exact (le_div_iff₀ (by positivity:0<v*(1+A))).mp tr
  have sc':=strip (Q:Measure (Vec p)) f fm m hm scale lo ok cf
  have tc(a d:ℝ)(dn:0≤d):τ {y| |Y y-a|≤d}≤ENNReal.ofReal (C*d+C*ε):=by
    have bound:=sc' a d dn
    have id(y:Rows m p):Y y=h*∑i,f (y i):=by
      unfold Y adjusted tangentHalf shift h f v
      rw [sum_add_distrib,←mul_sum]
      field_simp
      <;> ring_nf
      <;> rw [sq_sqrt np.le]
      <;> ring
    simp_rw [id]
    rw [mul_add] at bound
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal bound)
  have ym:Measurable Y:=adjusted_meas n b j sc.meas
  have e:=half_strip μ τ (fun x=> -z x) Y w 0 C (C*ε) cm.neg ym wm wi wn cp.le (mul_nonneg cp.le ep.le) tc
  have eq:{a:Ω×Rows m p| |(-z a.1)+Y a.2-0|≤w a.1}={a| |Y a.2-z a.1|≤w a.1}:=by
    ext a;change |(-z a.1)+Y a.2-0|≤_ ↔ |Y a.2-z a.1|≤_;rw [sub_zero,add_comm,sub_eq_add_neg]
  rw [eq] at e
  change (μ.prod τ).real _≤C*((∫x,w x ∂μ)+ε)
  rw [mul_add]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg cp.le (integral_nonneg wn)) (mul_nonneg cp.le ep.le)) e

end OrdinaryWildThreeHalves.EvenFit.Moving
