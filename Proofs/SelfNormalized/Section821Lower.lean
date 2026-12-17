import SelfNormalized.Section821Project
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
theorem lower_clean {n p:ℕ} [NeZero n] (P:ProbabilityMeasure (Vec p)) {L H U:ℝ}
    (j:Fin p) {s:ℝ} (s2:2≤s) (hp:0<H) (ah:s/sqrt n*H≤L)
    (B:Set (Rows n p)) (bm:MeasurableSet B) (lo:∀x∈B,s-1/s≤column x j):
    let a:=s/sqrt n
    let τ:=(sample P n).tilted (fun x=>∑i,a*cut H (x i j))
      let E:Set (Rows n p):={x| x∈B ∧ (∀i,|x i j|≤H) ∧ 1-1/s^2≤coordinateEmpiricalSquare j x}
    (∫x:Rows n p,exp (∑i,a*cut H (x i j)) ∂sample P n)≤exp (s^2/2+U) →
    (sample P n).real E≤exp (2+U)*exp (-(s^2)/2)*τ.real B:=by
  intro a τ E Z
  have sp:0<s:=by linarith
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let m:=sqrt (n:ℝ)
  have mp:0<m:=sqrt_pos.mpr np
  have ms:m^2=(n:ℝ):=sq_sqrt np.le
  have ap:0<a:=div_pos sp mp
  have s1:1≤s:=by linarith
  have s2one:1≤s^2:=(one_le_pow₀ s1)
  let g:=fun x:Rows n p=>∑i,a*cut H (x i j)
  have gm:Measurable g:=Finset.measurable_sum _ fun i _=>measurable_const.mul ((cut_measurable H).comp ((measurable_pi_apply j).comp (measurable_pi_apply i)))
  have gi:Integrable (fun x=>exp (g x)) (sample P n):=int_bdd _ gm.exp (V:=exp (∑_:Fin n, L)) (fun x=>by
    rw [abs_of_pos (exp_pos _)];apply exp_le_exp.mpr;apply Finset.sum_le_sum;intro i _
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_cut_cap hp.le _)) ap.le).trans ah)
  have cm:Measurable (fun x:Rows n p=>column x j):=by unfold column;fun_prop
  have qm:Measurable (coordinateEmpiricalSquare (n:=n) j):=by unfold coordinateEmpiricalSquare;fun_prop
  have caps(i:Fin n):MeasurableSet {x:Rows n p| |x i j|≤H}:=measurableSet_le (((measurable_pi_apply j).comp (measurable_pi_apply i)).abs) measurable_const
  have cape:MeasurableSet {x:Rows n p|∀i,|x i j|≤H}:=by
    rw [show {x:Rows n p|∀i,|x i j|≤H}=⋂i:Fin n,{x:Rows n p| |x i j|≤H} by ext x;simp]
    exact MeasurableSet.iInter caps
  have em:MeasurableSet E:=bm.inter (cape.inter (measurableSet_le measurable_const qm))
  have lower(x)(hx:x∈E):s^2-2≤g x:=by
    obtain ⟨member,good,scatter⟩:=hx
    let q:=coordinateEmpiricalSquare j x
    let Y:=∑i,x i j
    let V:=∑i,(x i j)^2
    let r:=sqrt q
    have vn:0≤V:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    have qn:0≤q:=div_nonneg vn np.le
    have rn:0≤r:=sqrt_nonneg _
    have r2:r^2=q:=sq_sqrt qn
    have eps:1/s^2≤1:=(div_le_one (sq_pos_of_pos sp)).mpr s2one
    have rlo:1-1/s^2≤r:=by
      by_cases u:1≤r
      · linarith only [u,show 0≤1/s^2 by positivity]
      · have k:=mul_nonneg rn (sub_nonneg.mpr (le_of_not_ge u));change 1-1/s^2≤q at scatter;nlinarith only [k,r2,scatter]
    have qpos:0<q:=by
      have s4:(2:ℝ)^2≤s^2:=pow_le_pow_left₀ (by norm_num) s2 2
      have frac:1/s^2<1:=(div_lt_one (sq_pos_of_pos sp)).mpr (by nlinarith only [s4])
      exact (sub_pos.mpr frac).trans_le scatter
    have vp:0<V:=by by_contra! b;exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg b np.le)) qpos
    have id:g x=s*(column x j*r):=by
      have e(i):cut H (x i j)=x i j:=if_pos (good i)
      dsimp only [g];simp_rw [e];rw [←Finset.mul_sum]
      change (s/m)*Y=s*((Y/sqrt V)*sqrt (V/n));rw [Real.sqrt_div vn];change (s/m)*Y=s*((Y/sqrt V)*(sqrt V/m))
      field_simp [(sqrt_pos.mpr vp).ne',mp.ne']
    have ss:s*(column x j)≥s^2-1:=by
      have low:s-1/s≤column x j:=lo x member
      have z:=mul_le_mul_of_nonneg_left low sp.le
      have eq:s*(s-1/s)=s^2-1:=by field_simp;ring
      rwa [eq] at z
    have prod:=mul_le_mul ss rlo (sub_nonneg.mpr eps) (show 0≤s*column x j from le_trans (sub_nonneg.mpr s2one) ss)
    have eq:(s^2-1)*(1-1/s^2)=s^2-2+1/s^2:=by field_simp;ring
    rw [id,←mul_assoc];exact (show s^2-2≤(s^2-1)*(1-1/s^2) by rw [eq];linarith only [show 0≤1/s^2 by positivity]).trans prod
  have sub:E⊆B:=fun _ h=>h.1
  have price:=tilted_event_pricing (sample P n) g (s^2-2) E em gi lower
  have h:=mul_le_mul (mul_le_mul_of_nonneg_right Z (exp_nonneg (-(s^2-2))))
    (measureReal_mono (μ:=τ) sub) (measureReal_nonneg) (mul_nonneg (exp_nonneg _) (exp_nonneg _))
  apply price.trans (h.trans_eq _)
  congr 1
  rw [←exp_add,←exp_add];congr 1;ring

theorem lower_tilt {M L Z0:ℝ} (Mn:0≤M) (_Zn:0≤Z0):∃ρ C:ℝ,0<ρ ∧ 0<C ∧
    ∀{n p:ℕ} [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) {κ K:ℝ},
    dataClass P M κ K → ∀(j:Fin p) {s h:ℝ},3≤s → s^3/sqrt n≤ρ → 0<h → (s/sqrt n)*h≤L → s*sqrt n/h^3≤Z0 →
    ∀(B:Set (Rows n p)),MeasurableSet B → (∀x∈B,s-1/s≤column x j) →
    let μ:=(sample P n).tilted (fun x=>∑i,(s/sqrt n)*cut h (x i j))
    (sample P n).real B≤C*exp (-(s^2)/2)*(μ.real B+1/n+n/(s*h^4)):=by
  obtain ⟨τ,V,τp,Vn,mills⟩:=observed_iid_coordinate_mills Mn
  let A:=4*(1+M)
  let ρ:=min (1/A) (min 1 (τ/16))
  let U:=exp (2+(M*Z0+(4+exp 1)*exp L*(1+M)))
  let LC:=864*(1+M)
  let H:=2*M*V*exp 3
  have Ap:0<A:=by dsimp only [A];positivity
  have A1:1≤A:=by dsimp only [A];linarith
  have Up:0<U:=exp_pos _
  have Ln:0≤LC:=by dsimp only [LC];positivity
  have Hn:0≤H:=by dsimp only [H];positivity
  have ρp:0<ρ:=by dsimp only [ρ];positivity
  refine ⟨ρ,U+LC+H,ρp,by positivity,?_⟩
  intro n p _ _ P κ K data j s h hs range hp lever bias B bm low μ
  let m:=sqrt (n:ℝ)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have mp:0<m:=sqrt_pos.mpr np
  have ms:m^2=(n:ℝ):=sq_sqrt np.le
  let t:=s-3/s
  have sp:0<s:=by linarith
  have s3:s^3≤m:=by apply (div_le_one mp).mp;exact range.trans ((min_le_right ..).trans (min_le_left ..))
  have sc:s^3/m≤1:=(div_le_one mp).mpr s3
  have s2nine:(3:ℝ)^2≤s^2:=pow_le_pow_left₀ (by norm_num) hs 2
  have st:t≤s:=by dsimp [t];linarith only [show 0≤3/s by positivity]
  have tlo:s/2≤t:=by dsimp only [t];rw [le_sub_iff_add_le,←le_sub_iff_add_le'];apply (div_le_iff₀ sp).mpr;nlinarith only [s2nine]
  have t1:1≤t:=(show 1≤s/2 by linarith only [hs]).trans tlo
  have tp:0<t:=zero_lt_one.trans_le t1
  have small:2*((1+t)^3/m)≤τ:=by
    have u:=pow_le_pow_left₀ (show 0≤1+t by positivity) (by linarith only [st,hs]:1+t≤2*s) 3
    have v:=div_le_div_of_nonneg_right u mp.le
    have eq:(2*s)^3/m=8*(s^3/m):=by ring
    have rc:s^3/m≤τ/16:=range.trans ((min_le_right ..).trans (min_le_right ..))
    rw [eq] at v;linarith only [v,rc]
  have n4:4≤n:=by
    have low:(3:ℝ)^3≤s^3:=pow_le_pow_left₀ (by norm_num) hs 3
    have m2:2≤m:=by linarith
    have z:=pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)) m2 2
    rw [ms] at z;exact_mod_cast (show (4:ℝ)≤n by linarith)
  have scal:4*(1+M)*s^6≤n:=by
    have z:s^3/m≤1/A:=range.trans (min_le_left ..)
    have z':s^3≤m/A:=((div_le_iff₀ mp).mp z).trans_eq (by ring)
    have za:A*s^3≤m:=by rw [mul_comm];exact (le_div_iff₀ Ap).mp z'
    have y:=mul_le_mul za s3 (show 0≤s^3 by positivity) mp.le
    rw [←sq,ms] at y
    exact (by dsimp only [A];ring :4*(1+M)*s^6=A*s^3*s^3).le.trans y
  let E:Set (Rows n p):={x| x∈B ∧ (∀i,|x i j|≤h) ∧ 1-1/s^2≤coordinateEmpiricalSquare j x}
  let Small:Set (Rows n p):={x|coordinateEmpiricalSquare j x≤1-1/s^2}
  let Large:Set (Rows n p):={x| (∃i,h < |x i j|) ∧ t^2+2≤(column x j)^2}
  have meet:B⊆E∪Small∪Large:=by
    intro x hx;by_cases us:1-1/s^2≤coordinateEmpiricalSquare j x
    · by_cases good:∀i,|x i j|≤h
      · exact Or.inl (Or.inl ⟨hx,good,us⟩)
      · apply Or.inr;push_neg at good;refine ⟨good,?_⟩
        have lo:=low x hx
        have diff:0≤s-1/s:=by rw [sub_nonneg];apply (div_le_iff₀ sp).mpr;nlinarith only [s2nine]
        have a:=pow_le_pow_left₀ diff lo 2
        have id:(s-1/s)^2-(t^2+2)=(2*s^2-8)/s^2:=by dsimp only [t];field_simp;ring
        have goodd:0≤(2*s^2-8)/s^2:=div_nonneg (by nlinarith only [s2nine]) (sq_nonneg _)
        exact (by linarith only [id,goodd]:t^2+2≤(s-1/s)^2).trans a
    · exact Or.inl (Or.inr (le_of_not_ge us))
  let a:=s/m
  let c:=(4+exp 1)*exp L
  have g:(∫x:Rows n p,exp (∑i,(s/sqrt n)*cut h (x i j)) ∂sample P n)≤exp (s^2/2+(M*Z0+c*(1+M))):=by
    apply (cut_linear_mgf_general P data j hp (div_nonneg sp.le mp.le) lever).trans
    apply exp_le_exp.mpr
    have eq:(n:ℝ)*(a*(M/h^3)+a^2/2+c*a^3*(1+M))=M*(s*m/h^3)+s^2/2+c*(1+M)*(s^3/m):=by dsimp only [a];rw [←ms];field_simp;ring
    change _≤s^2/2+(M*Z0+c*(1+M));change (n:ℝ)*(a*(M/h^3)+a^2/2+c*a^3*(1+M))≤_
    rw [eq]
    have cpos:0≤c*(1+M):=by dsimp [c];positivity
    linarith only [mul_le_mul_of_nonneg_left bias Mn,mul_le_mul_of_nonneg_left sc cpos]
  have clean:(sample P n).real E≤U*exp (-(s^2)/2)*μ.real B:=lower_clean P j (by linarith) hp lever B bm low g
  have floor:(sample P n).real Small≤LC*exp (-(s^2)/2)/n:=lower_square P data j (by linarith) scal
  have big:(sample P n).real Large≤H*exp (-(s^2)/2)*(n/(s*h^4)):=by
    have z:=high_observation_debit P data mills Vn j hp n4 t1 small
    have tail: exp (-(t^2)/2)≤exp 3*exp (-(s^2)/2):=by
      rw [←exp_add];apply exp_le_exp.mpr
      have eq:t^2=s^2-6+(3/s)^2:=by dsimp only [t];field_simp;ring
      linarith only [eq,sq_nonneg (3/s)]
    have inv:1/t≤2/s:=(div_le_div_iff₀ tp sp).mpr (by simpa only [one_mul,mul_comm (2:ℝ) t] using (div_le_iff₀ (by norm_num:0<(2:ℝ))).mp tlo)
    have wt:V*exp (-(t^2)/2)/t≤V*(exp 3*exp (-(s^2)/2))*(2/s):=by
      rw [div_eq_mul_one_div];exact mul_le_mul (mul_le_mul_of_nonneg_left tail Vn) inv (by positivity) (by positivity)
    have hc:0≤(n:ℝ)*(M/h^4):=by positivity
    apply z.trans ((mul_le_mul_of_nonneg_left wt hc).trans_eq _)
    dsimp only [H];field_simp;ring
  have sum:=((measureReal_mono (μ:=sample P n) meet).trans (measureReal_union_le ..)).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add clean floor)) big)
  apply sum.trans
  let f:=exp (-(s^2)/2)
  have c₁:U≤U+LC+H:=by linarith
  have c₂:LC≤U+LC+H:=by linarith
  have c₃:H≤U+LC+H:=by linarith
  have h₁:=mul_le_mul_of_nonneg_right c₁ (mul_nonneg (exp_nonneg (-(s^2)/2)) (show 0≤μ.real B from measureReal_nonneg))
  have h₂:=mul_le_mul_of_nonneg_right c₂ (show 0≤f/n by dsimp only [f];positivity)
  have h₃:=mul_le_mul_of_nonneg_right c₃ (show 0≤f*(n/(s*h^4)) by dsimp only [f];positivity)
  change U*f*μ.real B+LC*f/n+H*f*(n/(s*h^4))≤(U+LC+H)*f*(μ.real B+1/n+n/(s*h^4))
  change U*(f*μ.real B)≤(U+LC+H)*(f*μ.real B) at h₁
  convert add_le_add (add_le_add h₁ h₂) h₃ using 1 <;> ring

end OrdinaryWildThreeHalves.EvenFit.Moving
