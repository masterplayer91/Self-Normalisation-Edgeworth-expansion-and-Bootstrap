import SelfNormalized.Section820BandGood
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip EvenFit
set_option maxHeartbeats 1800000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U:ℝ}

/-- A common spectral certificate at the uncentered product law.
It remains usable after the observed mean is subtracted on both
retention masks. The constant R may be increased afterwards. -/
theorem product_spectral (kp:0<κ) {b:ℝ} (bp:0<b):
    ∃A S:ℝ,0<A ∧ 0<S ∧ ∀(n p:ℕ) [NeZero n] [NeZero p]
      (P:ProbabilityMeasure (Vec p)),dataClass P M κ U →
      (sample P n).real (⋃k∈Finset.Icc 1 (truncOrder (rate n p)),
        spectralFailure κ A (bandTop n p b) k) ≤ S*rate n p^2:=by
  obtain ⟨A,S,ap,sp,H⟩:=FineStrip.spectral_cost (M:=M) (K:=U) (L:=0) kp bp
  refine ⟨A,S,ap,sp,?_⟩
  intro n p _ _ P data
  have v:=H n p P data (fun _=>0) measurable_const (by simp)
  dsimp only at v
  simp only [mul_zero,neg_zero,exp_zero,one_mul,sum_const_zero] at v
  have law:(sample P n).tilted (fun _=>0)=sample P n:=tilted_zero _
  rw [law] at v
  exact v

/-- The actual centered first-stage sample satisfies the second-stage
band condition after the diagnostic mask is applied. All probabilities
are joint in the original sample and its first-stage multipliers. -/
theorem refit_band {b b₀ M₁:ℝ} (wt:weightClass ν B) (mn:0≤M) (kp:0<κ)
    (bp:0<b) (bu:b≤1) (tp:0<b₀) (tu:b₀≤1) (scale:b₀*(B+1)≤b/4)
    (mu:B^4*M≤M₁):
    ∃R₀:ℝ,0<R₀ ∧ ∀R≥R₀,∃K:ℝ,0<K ∧
    ∀(n p:ℕ)[NeZero n][NeZero p](P:ProbabilityMeasure (Vec p)),
    dataClass P M κ U →
    ((sample P n).prod (sample ν n)).real
      {z|bandProxy b₀ b z.1 z.2∈originalLinearBandBad M₁ (κ/4) B b R 0}≤K*rate n p^2:=by
  obtain ⟨w,wb⟩:=wt.2.2.exists
  have bn:0≤B:=(abs_nonneg w).trans wb
  have hn:0≤M₁:=(by positivity:0≤B^4*M).trans mu
  obtain ⟨A,S,_,sp,spec⟩:=product_spectral (M:=M₁) (U:=U) kp bp
  refine ⟨max 16 (2*(A+1)),lt_of_lt_of_le (by norm_num) (le_max_left ..),?_⟩
  intro R r
  have r16:16≤R:=(le_max_left ..).trans r
  have ar:2*(A+1)≤R:=(le_max_right ..).trans r
  obtain ⟨δ,dp,geo⟩:=band_geometry bn mn hn kp bp tp r16
  refine ⟨(6+S)+1/δ^2,by positivity,?_⟩
  intro n p _ _ P data
  by_cases sm:rate n p≤δ
  · have fit:=geo n p sm
    have ru:rate n p≤1:=fit.ru.trans (by norm_num)
    let μ:=(sample P n).prod (sample ν n)
    let Q:=jointRaw P ν
    have qdata:dataClass Q M₁ κ U:=by
      have z:=jointRaw_data wt data
      exact ⟨fun j=>⟨(z.1 j).1,(z.1 j).2.1,(z.1 j).2.2.1,(z.1 j).2.2.2.trans mu⟩,z.2⟩
    let F:=⋃k∈Finset.Icc 1 (truncOrder (rate n p)),spectralFailure (p:=p) (n:=n) κ A (bandTop n p b) k
    let E:Set (Rows n p × Vec n):=Prod.fst ⁻¹' bandE n p M b₀
    let G:Set (Rows n p × Vec n):=Prod.snd ⁻¹' multE n p B
    let T:=(fun z:Rows n p × Vec n=>pairRows z.1 z.2) ⁻¹' (bandE n p M₁ b ∪ F)
    have first:MeasurePreserving Prod.fst μ (sample P n):=⟨measurable_fst,by simp [μ]⟩
    have second:MeasurePreserving Prod.snd μ (sample ν n):=⟨measurable_snd,by simp [μ]⟩
    have e₁:μ.real E≤2*rate n p^2:=
      (ENNReal.toReal_mono (measure_ne_top _ _) (first.measure_preimage_le _)).trans
      (bandE_cost data tp tu ru)
    have e₂:μ.real G≤2*rate n p^2:=
      (ENNReal.toReal_mono (measure_ne_top _ _) (second.measure_preimage_le _)).trans
      (multE_cost wt bn fit.ru)
    have e₃:μ.real T≤2*rate n p^2+S*rate n p^2:=
      (ENNReal.toReal_mono (measure_ne_top _ _) ((jointRaw_mp P ν n).measure_preimage_le _)).trans
        ((measureReal_union_le ..).trans (add_le_add (bandE_cost qdata bp bu ru) (spec n p Q qdata)))
    have sub:{z:Rows n p × Vec n|bandProxy b₀ b z.1 z.2∈originalLinearBandBad M₁ (κ/4) B b R 0}
        ⊆ (E∪G)∪T:=by
      intro z hz
      by_contra bad
      have a:z∉E:=fun h=>bad (Or.inl (Or.inl h))
      have s:z∉G:=fun h=>bad (Or.inl (Or.inr h))
      have h:z∉T:=fun u=>bad (Or.inr u)
      exact band_proxy_good bn kp tp.le bp hn scale r16 ar fit a (fun u=>h (Or.inl u)) s (fun u=>h (Or.inr u)) hz
    apply (measureReal_mono (μ:=μ) sub).trans
    apply (measureReal_union_le ..).trans
    apply (add_le_add ((measureReal_union_le ..).trans (add_le_add e₁ e₂)) e₃).trans
    rw [add_mul]
    linarith only [show 0≤(1/δ^2)*rate n p^2 by positivity]
  · apply measureReal_le_one.trans
    have z:δ^2≤rate n p^2:=pow_le_pow_left₀ dp.le (le_of_not_ge sm) _
    exact (le_of_eq (one_div_mul_cancel (sq_pos_of_pos dp).ne').symm).trans
      (mul_le_mul (le_add_of_nonneg_left (by positivity)) z (sq_nonneg _) (by positivity))

end OrdinaryWildThreeHalves.EvenFit.One
