import SelfNormalized.Section820BandCost
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip EvenFit
set_option maxHeartbeats 1800000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U:ℝ}

variable {b₀ b R A M₁:ℝ}
structure BandFits (n p:ℕ) (M M₁ κ B b₀ b R:ℝ):Prop where
  ru:rate n p≤1/2
  mr:1≤(truncOrder (rate n p):ℝ)
  mid:4≤bandMid n p b
  nested:bandMid n p b≤bandTop n p b
  core:R*(truncOrder (rate n p):ℝ)^2≤(bandMid n p b)^2
  tiny:(truncOrder (rate n p):ℝ)*(bandH n p M₁ b)^2≤min 1 ((κ/4)/8)
  shift:(truncOrder (rate n p):ℝ)*(B*bandH n p M b₀)^2≤min 1 (κ/8)
  mean:8*(B+1)*bandQ n p*bandH n p M b₀≤(bandTop n p b/4)/n

theorem band_threshold (a:ℝ) {e:ℝ} (ep:0<e):
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ δ → a*r ≤ e := by
  refine ⟨e/(1+|a|),by positivity,?_⟩
  intro r rn rd
  have z:=(le_div_iff₀ (by positivity:0<1+|a|)).mp rd
  rw [mul_comm] at z
  exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self a]:a≤1+|a|) rn).trans z

theorem bandH_bounds [NeZero n] [NeZero p] (mn:0≤M) (bp:0<b) (rp:0<rate n p) (ru:rate n p≤1):
    bandH n p M b≤bandX M b*bandQ n p ∧
    (truncOrder (rate n p):ℝ)*(bandH n p M b)^2≤(bandX M b)^2*uniformOrderConstant*rate n p:=by
  have m1:=(trunc_order_price rp ru).1
  have bounds:=centered_band_window (n:=n) (p:=p) (L:=0) (V:=0)
    mn bp le_rfl (A:=0) (B:=0) (U:=0) le_rfl le_rfl le_rfl m1 le_rfl ru (a:=0) (by simp)
  dsimp only at bounds
  simp only [mul_zero,exp_zero,abs_zero,zero_mul,zero_add,show (1:ℝ)+3=4 by norm_num] at bounds
  exact ⟨bounds.2.1,bounds.2.2.1⟩

theorem band_geometry (bn:0≤B) (mn:0≤M) (hn:0≤M₁) (kp:0<κ)
    (bp:0<b) (tp:0<b₀) (r16:16≤R):
    ∃δ:ℝ,0<δ ∧ ∀(n p:ℕ)[NeZero n][NeZero p],rate n p≤δ→BandFits n p M M₁ κ B b₀ b R:=by
  obtain ⟨e₁,p₁,c₁⟩:=band_threshold (R*((40:ℝ)^8*exp 1)) (sq_pos_of_pos bp)
  obtain ⟨e₂,p₂,c₂⟩:=band_threshold ((bandX M₁ b)^2*uniformOrderConstant)
    (by positivity:0<min (1:ℝ) ((κ/4)/8))
  obtain ⟨e₃,p₃,c₃⟩:=band_threshold (B^2*((bandX M b₀)^2*uniformOrderConstant))
    (by positivity:0<min (1:ℝ) (κ/8))
  obtain ⟨e₄,p₄,c₄⟩:=band_threshold (8*(B+1)*bandX M b₀) (by positivity:0<b/4)
  refine ⟨min (min (min (1/2) e₁) (min e₂ e₃)) e₄,by positivity,?_⟩
  intro n p _ _ rs
  simp only [le_min_iff] at rs
  obtain ⟨⟨⟨half,rc⟩,⟨rd,re⟩⟩,rf⟩:=rs
  have rp:0<rate n p:=by
    rw [rate_sqrt_form]
    have dd:=zero_lt_one.trans_le (logSize_ge_one n p)
    have t:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    positivity
  have ru:rate n p≤1:=by linarith
  let m:ℝ:=truncOrder (rate n p)
  have m1:1≤m:=by unfold m;exact_mod_cast (trunc_order_price rp ru).1
  have mp:0<m:=by linarith
  have rn:0<R:=by linarith
  have D1:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le D1
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have core:R*m^2≤(bandMid n p b)^2:=by
    have s:=raw_rows_fit_core_cutoff rn bp rp ru (c₁ _ rp.le rc)
    have e:√(logSize n p)≤logSize n p:=by
      exact (le_mul_of_one_le_left (sqrt_nonneg _) (one_le_sqrt.mpr D1)).trans_eq
        (by rw [←sq,sq_sqrt dp.le])
    exact s.trans (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (mul_pos mp (sqrt_pos.mpr dp))
        (mul_le_mul_of_nonneg_left e mp.le)) _)
  have four:4≤bandMid n p b:=by
    have z:16≤bandMid n p b^2:=(r16.trans (le_mul_of_one_le_right rn.le (one_le_pow₀ m1))).trans core
    have h:0≤bandMid n p b:=by unfold bandMid;positivity
    nlinarith only [h,z]
  have nest:bandMid n p b≤bandTop n p b:=
    div_le_div_of_nonneg_left (by positivity) (sqrt_pos.mpr dp)
      (le_mul_of_one_le_left (by positivity) m1)
  refine ⟨half,m1,four,nest,core,(bandH_bounds hn bp rp ru).2.trans (c₂ _ rp.le rd),?_,?_⟩
  · have a:=(bandH_bounds mn tp rp ru).2
    rw [mul_pow,←mul_assoc,mul_comm _ (B^2),mul_assoc]
    exact (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans
      ((mul_assoc ..).symm.le.trans (c₃ _ rp.le re))
  · apply (mul_le_mul_of_nonneg_left (bandH_bounds mn tp rp ru).1 (by unfold bandQ;positivity)).trans
    have key:(8*(B+1)*bandX M b₀)*rate n p≤b/4:= c₄ _ rp.le rf
    have eq:bandQ n p*bandQ n p=rate n p*(√n/√(logSize n p)/n):=by
      rw [bandQ,rate_sqrt_form,←sq,div_pow,sq_sqrt dp.le,sq_sqrt np.le]
      field_simp;ring
    calc
      _ = (8*(B+1)*bandX M b₀)*(bandQ n p*bandQ n p):=by ring
      _ = ((8*(B+1)*bandX M b₀)*rate n p)*(√n/√(logSize n p)/n):=by rw [eq];ring
      _ ≤ (b/4)*(√n/√(logSize n p)/n):=mul_le_mul_of_nonneg_right key (by positivity)
      _ = _:=by unfold bandTop;ring

end OrdinaryWildThreeHalves.EvenFit.One
