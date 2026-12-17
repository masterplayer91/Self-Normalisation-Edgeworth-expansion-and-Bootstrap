import Self_Normalized_Bootstrap
open MeasureTheory Real Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.LaplaceStrip

/-- An exponentially weighted one-sided tail is controlled by the interval concentration
at the inverse tilt. The bound is uniform in the endpoint and accommodates atoms. -/
theorem calibrated_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S:Ω→ℝ) (sm : Measurable S) {a U : ℝ} (ap : 0<a) (up : 0≤U)
    (window : ∀ v:ℝ, μ.real {x | v≤S x ∧ S x≤v+1/a} ≤ U) (y:ℝ) :
    (μ.withDensity (fun x=>ENNReal.ofReal (exp (-(a*(S x-y)))))) {x | y≤S x} ≤
       ENNReal.ofReal ((1-exp (-1))⁻¹*U) := by
  let R := μ.withDensity (fun x=>ENNReal.ofReal (exp (-(a*(S x-y)))))
  let A := fun l:ℕ=>{x | (l:ℝ)≤a*(S x-y) ∧ a*(S x-y)≤(l:ℝ)+1}
  have am (l:ℕ) : MeasurableSet (A l) := (measurableSet_le measurable_const (measurable_const.mul (sm.sub_const y))).inter
    (measurableSet_le (measurable_const.mul (sm.sub_const y)) measurable_const)
  have cover : {x | y≤S x} ⊆ ⋃ l,A l := by
    intro x hx;change y≤S x at hx
    let u:=a*(S x-y);have u0 : 0≤u := mul_nonneg ap.le (sub_nonneg.mpr hx)
    apply mem_iUnion.mpr;exact ⟨⌊u⌋₊,Nat.floor_le u0,(Nat.lt_floor_add_one u).le⟩
  have part (l:ℕ) : R (A l)≤ENNReal.ofReal ((exp (-1))^l*U) := by
    have inc : A l⊆{x | y+l/a≤S x ∧ S x≤y+l/a+1/a} := by
      intro x hx;obtain ⟨lo,hi⟩:=hx
      constructor
      · have u : (l:ℝ)/a ≤ S x-y := (div_le_iff₀ ap).mpr (by simpa [mul_comm] using lo)
        linarith
      · have u : S x-y ≤ ((l:ℝ)+1)/a := (le_div_iff₀ ap).mpr (by simpa [mul_comm] using hi)
        rw [add_div] at u;linarith
    have w := (measureReal_mono inc).trans (window (y+l/a))
    have wk : μ (A l)≤ENNReal.ofReal U := by rw [← ofReal_measureReal];exact ENNReal.ofReal_le_ofReal w
    change μ.withDensity _ (A l) ≤ _
    rw [withDensity_apply _ (am l), ENNReal.ofReal_mul (pow_nonneg (exp_pos _).le _)]
    calc
      _ ≤ ∫⁻ _ in A l, ENNReal.ofReal ((exp (-1))^l) ∂μ := by
        apply lintegral_mono_ae;filter_upwards [ae_restrict_mem (μ:=μ) (am l)] with x hx
        apply ENNReal.ofReal_le_ofReal;rw [←Real.exp_nat_mul];apply Real.exp_le_exp.mpr
        linarith [hx.1]
      _ = ENNReal.ofReal ((exp (-1))^l)*μ (A l) := by simp
      _ ≤ _ := mul_le_mul_left' wk _
  have geom := summable_geometric_of_lt_one (exp_pos (-1)).le (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0))
  apply ((measure_mono (μ:=R) cover).trans (measure_iUnion_le A)).trans
  apply (ENNReal.tsum_le_tsum part).trans_eq
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun l=>mul_nonneg (pow_nonneg (exp_pos _).le _) up) (geom.mul_right U),tsum_mul_right,
    tsum_geometric_of_lt_one (exp_pos (-1)).le (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0))]

/-- Exact conditional rare-mark comparison. The center can depend on every entry in the
selected half, the opposite half supplies its own interval-concentration bound. -/
theorem one_marked_half {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S V : X→ℝ) (T : Y→ℝ) (sm : Measurable S) (vm : Measurable V) (tm : Measurable T)
    {a K L U : ℝ} (ap : 0<a) (up : 0≤U) (scale : a*K≤L)
    (window : ∀ y:ℝ, ν.real {z | y≤T z ∧ T z≤y+1/a} ≤ U) (x b : ℝ) :
    let R := (μ.prod ν).withDensity (fun z=>ENNReal.ofReal (exp (-(a*(S z.1+T z.2-x)))))
    R {z | b≤|V z.1| ∧ x-K*|V z.1|≤S z.1+T z.2} ≤
      ENNReal.ofReal (((1-exp (-1))⁻¹*U)*exp (-((L-a*K)*b))) *
      ∫⁻ u,ENNReal.ofReal (exp (L*|V u|)) ∂μ := by
  intro R
  let H := fun u:X=>x-K*|V u|-S u
  let B := {z : X×Y | b≤|V z.1| ∧ x-K*|V z.1|≤S z.1+T z.2}
  let W := fun z : X×Y => ENNReal.ofReal (exp (-(a*(S z.1+T z.2-x))))
  let C := (1-exp (-1))⁻¹*U
  have em : exp (-1)<1 := exp_lt_one_iff.mpr (by norm_num)
  have cp : 0≤C := mul_nonneg (inv_nonneg.mpr (by linarith)) up
  have bm : MeasurableSet B := by
    apply MeasurableSet.inter (measurableSet_le measurable_const (vm.abs.comp measurable_fst))
    exact measurableSet_le (measurable_const.sub (measurable_const.mul (vm.abs.comp measurable_fst)))
      ((sm.comp measurable_fst).add (tm.comp measurable_snd))
  have wm : Measurable W := by unfold W;fun_prop
  change (μ.prod ν).withDensity W B≤_
  rw [withDensity_apply _ bm,←lintegral_indicator bm,lintegral_prod _ (wm.indicator bm).aemeasurable]
  have point (u:X) : (∫⁻ y,B.indicator W (u,y) ∂ν) ≤
    ENNReal.ofReal (C*exp (-((L-a*K)*b))) * ENNReal.ofReal (exp (L*|V u|)) := by
    by_cases keep : b≤|V u|
    · let F := {y:Y | H u≤T y}
      have fm : MeasurableSet F := measurableSet_le measurable_const tm
      have lift : (fun y=>B.indicator W (u,y))=fun y=>ENNReal.ofReal (exp (a*K*|V u|))*
        F.indicator (fun y=>ENNReal.ofReal (exp (-(a*(T y-H u))))) y := by
        funext y
        by_cases hy : H u≤T y
        · have hb : (u,y)∈B := ⟨keep,by dsimp [H] at hy;linarith⟩
          rw [B.indicator_of_mem hb,F.indicator_of_mem hy,←ENNReal.ofReal_mul (exp_pos _).le,←Real.exp_add]
          dsimp [W,H];congr 2;ring
        · have hb : (u,y)∉B := fun h=>hy (by obtain ⟨_,b_1⟩:=h;dsimp [H];linarith)
          rw [B.indicator_of_not_mem hb,F.indicator_of_not_mem hy,mul_zero]
      rw [show (∫⁻ y,B.indicator W (u,y) ∂ν)=∫⁻ y,(fun y=>B.indicator W (u,y)) y ∂ν from rfl,lift,
        lintegral_const_mul _ ((((measurable_const.mul (tm.sub_const (H u))).neg.exp).ennreal_ofReal).indicator fm),lintegral_indicator fm]
      have Ht := calibrated_tail ν T tm ap up window (H u)
      rw [withDensity_apply _ fm] at Ht
      apply (mul_le_mul_left' Ht _).trans
      rw [←ENNReal.ofReal_mul (exp_pos _).le,←ENNReal.ofReal_mul (mul_nonneg cp (exp_pos _).le)]
      apply ENNReal.ofReal_le_ofReal
      change exp (a*K*|V u|)*C≤C*exp (-((L-a*K)*b))*exp (L*|V u|)
      have e : exp (a*K*|V u|) ≤ exp (-((L-a*K)*b))*exp (L*|V u|) := by
        rw [←exp_add];apply exp_le_exp.mpr;nlinarith [mul_nonneg (sub_nonneg.mpr scale) (sub_nonneg.mpr keep)]
      nlinarith [mul_le_mul_of_nonneg_left e cp]
    · have z (y:Y) : B.indicator W (u,y)=0 := B.indicator_of_not_mem (fun h=>keep h.1) W
      simp [z]
  apply (lintegral_mono point).trans_eq
  rw [lintegral_const_mul _ ((measurable_const.mul vm.abs).exp.ennreal_ofReal)]

/-- On a compactly capped square-root face, disagreement for either endpoint convention
forces a large square mark and a positive excursion on the same half. The scale floor at
V=−1 is included explicitly. Reflection or complementation preserves disagreement. -/
theorem cap_crossing {z x v w b θ : ℝ} (hx : 0≤x) (hv : -1≤v+w) (_hb : 0≤b)
    (t0 : 0≤θ) (t1 : θ≤1) (keep : |v+w|≤b → θ=1) (empty : sqrt (1+(v+w))=0 → z=0)
    (weak:Bool)
    (diff : let d:=sqrt (1+(v+w));let e:=1+(v+w)/2+θ*CapFourier.root0 (v+w)
      ¬ ((if weak then x≤z/d else x<z/d) ↔ (if weak then x≤z/e else x<z/e))) :
    (b/2≤|v| ∧ x-x*|v|≤z-x*(v+w)/2) ∨
    (b/2≤|w| ∧ x-x*|w|≤z-x*(v+w)/2) := by
  let V := v+w
  let d := sqrt (1+V)
  let e := 1+V/2+θ*CapFourier.root0 V
  change ¬ ((if weak then x≤z/d else x<z/d) ↔ (if weak then x≤z/e else x<z/e)) at diff
  have bad : b < |V| := by
    by_contra! h
    have ss : e=d := by dsimp [e,d,CapFourier.root0];rw [keep h];ring
    exact diff (by rw [ss])
  have dlo : 1+V/2-|V|/2 ≤ d := by
    by_cases h:0≤V
    · rw [abs_of_nonneg h];have s : 1≤d := Real.one_le_sqrt.mpr (by linarith)
      linarith
    · rw [abs_of_nonpos (le_of_not_ge h)];have h1 : 0≤1+V := by dsimp [V];linarith
      have s0 := sqrt_nonneg (1+V);have ss := sq_sqrt h1
      rw [show 1+V/2- -V/2=1+V by ring];dsimp [d];apply Real.le_sqrt_of_sq_le
      simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left (show 1+V≤1 by linarith) h1
  have q0 : 0≤1+V/2 := by dsimp [V];linarith
  have ea : e=(1-θ)*(1+V/2)+θ*d := by dsimp [e,d,CapFourier.root0];ring
  have ep : 0≤e := by rw [ea];exact add_nonneg (mul_nonneg (sub_nonneg.mpr t1) q0) (mul_nonneg t0 (sqrt_nonneg _))
  have elo : 1+V/2-|V|/2 ≤ e := by
    rw [ea];nlinarith [mul_nonneg t0 (sub_nonneg.mpr dlo),mul_nonneg (sub_nonneg.mpr t1) (abs_nonneg V)]
  have ez : e=0 → z=0 := by
    intro he;by_cases d0:d=0
    · exact empty d0
    · have dp := lt_of_le_of_ne (sqrt_nonneg (1+V)) (Ne.symm d0)
      have qp : 0<1+V/2 := by dsimp [V];linarith
      by_cases θ0 : θ=0
      · rw [ea,θ0] at he;linarith
      · have pos := mul_pos (lt_of_le_of_ne t0 (Ne.symm θ0)) dp
        have pos' := mul_nonneg (sub_nonneg.mpr t1) q0
        rw [ea] at he;linarith
  have exc : x≤z/d ∨ x≤z/e := by
    by_cases L:x≤z/d
    · exact Or.inl L
    by_cases R:x≤z/e
    · exact Or.inr R
    exact False.elim (diff (by cases weak <;> simp [L,R,not_lt.mpr (le_of_not_ge L),not_lt.mpr (le_of_not_ge R)]))
  have clear {s:ℝ} (s0 : 0≤s) (sf : s=0→z=0) (h : x≤z/s) : x*s≤z := by
    rcases eq_or_lt_of_le s0 with a|a
    · rw [←a,sf a.symm,mul_zero]
    · exact (le_div_iff₀ a).mp h
  have lower : x*(1+V/2-|V|/2)≤z := by
    rcases exc with ex|ex
    · exact (mul_le_mul_of_nonneg_left dlo hx).trans (clear (sqrt_nonneg _) empty ex)
    · exact (mul_le_mul_of_nonneg_left elo hx).trans (clear ep ez ex)
  have vv := abs_add_le v w
  rcases le_total |v| |w| with vw|wv
  · right;constructor
    · dsimp [V] at bad;linarith
    · have vv' : |V|≤2*|w| := by dsimp [V];linarith
      change x-x*|w|≤z-x*V/2;nlinarith [mul_le_mul_of_nonneg_left vv' hx]
  · left;constructor
    · dsimp [V] at bad;linarith
    · have vv' : |V|≤2*|v| := by dsimp [V];linarith
      change x-x*|v|≤z-x*V/2;nlinarith [mul_le_mul_of_nonneg_left vv' hx]

end SelfNormalized.LaplaceStrip
end
