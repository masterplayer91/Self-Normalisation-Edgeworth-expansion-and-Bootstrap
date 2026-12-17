import EventualMarkBounds
namespace SelfNormalized.MarkWindow
open Filter Real MeasureTheory Set Student PositiveScalar Specification FractionalCalibration CountedTailExpansion
open MomentSeparation SharpArbitraryMarks DeletedGaussianTail
open scoped Topology
noncomputable section
abbrev amp (x:ℕ→ℝ) (m:ℕ):ℝ:=sqrt (m:ℝ)/x m
abbrev r (q:ℝ) (x:ℕ→ℝ) (m:ℕ):ℝ:=intensity q (x m) m
abbrev θ (q:ℝ) (x:ℕ→ℝ) (m:ℕ):ℝ:=((m+1:ℕ):ℝ)*r q x m
abbrev K:ℝ:=2*MarkedSampleDeletion.constant*(exp 1)^2
variable {I:Type*} [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
abbrev ν (W:Weights I) (a:I→ℝ) (x:ℕ→ℝ) (m:ℕ):=scaled W a 1 (amp x m) 1
abbrev F (W:Weights I) (a:I→ℝ) (x:ℕ→ℝ) (m:ℕ):ℝ:=fixed (m+1) 1 (ν W a x m) (x m)
abbrev t (W:Weights I) (a:I→ℝ) (q:ℝ) (x:ℕ→ℝ) (m:ℕ):ℝ:=
 mixed (m+1) (ν W a x m) (1-r q x m).toNNReal (r q x m).toNNReal (x m)
theorem non (q:ℝ) (x:ℕ→ℝ) (m:ℕ):0≤r q x m:=by unfold r intensity;positivity
theorem rare (q:ℝ) (x:ℕ→ℝ) (h:Tendsto (θ q x) atTop (𝓝 0)):∀ᶠ m:ℕ in atTop,
 r q x m≤1/2 ∧ θ q x m*exp 1≤1/2 := by
 have v:=h.mul_const (exp 1)
 rw [zero_mul] at v
 filter_upwards [h.eventually_lt_const (by norm_num:(0:ℝ)<1/2),v.eventually_lt_const (by norm_num:(0:ℝ)<1/2)] with m h₁ h₂
 have le:r q x m≤θ q x m:=by unfold θ;push_cast;nlinarith [mul_nonneg (Nat.cast_nonneg m) (non q x m)]
 exact ⟨le.trans h₁.le,h₂.le⟩
theorem upper (W:Weights I) (a:I→ℝ) (p:ℕ→ℕ) (x:ℕ→ℝ) (q:ℝ) (hx:Tendsto x atTop atTop)
 (big:Tendsto (fun m:ℕ=>(m:ℝ)/(x m)^4) atTop atTop) (hz:Tendsto (θ q x) atTop (𝓝 0))
 (quant:∀ᶠ m in atTop,(p m:ℝ)*Q (x m)=1) :
 ∀ᶠ m:ℕ in atTop, (p m:ℝ)*t W a q x m ≤2 := by
 have base:=EventualMarkBounds.baseline x hx big
 have f:=FullSingleLimit.limit W a id x tendsto_id hx big
 have H:=(base.add (hz.mul f)).add ((hz.pow 2).const_mul K)
 simp only [zero_mul,add_zero,zero_pow (by decide:2≠0),mul_zero] at H
 filter_upwards [H.eventually_lt_const (by norm_num:(1:ℝ)<2),EventualMarkBounds.size x hx big,
   rare q x hz,quant,hx.eventually_ge_atTop 1] with m hh siz rr qq x1
 letI:=row_prob W a (by norm_num:(0:ℝ)≤1) (by norm_num) (amp x m) 1
 have r0:=non q x m
 have r1:r q x m≤1:=by linarith [rr.1]
 have bound:=UpperTailAtExtreme.upper (m+1) (by omega) (ν W a x m) r0 r1 x1 rr.2 siz
 have pos:=CriticalProducts.gaussian_survival_pos (x m)
 have Qp:0<Q (x m):=pos
 have pp:(p m:ℝ)=(Q (x m))⁻¹:=by apply (mul_left_inj' Qp.ne').mp;rw [qq,inv_mul_cancel₀ Qp.ne']
 rw [pp,inv_mul_eq_div]
 apply le_trans (div_le_div_of_nonneg_right (show t W a q x m≤_ from by simpa [t,Real.toNNReal_of_nonneg r0,Real.toNNReal_of_nonneg (sub_nonneg.mpr r1)] using bound) Qp.le)
 change (iidNormal (m+1)).real _/Q (x m)+θ q x m*(F W a x m/Q (x m))+K*(θ q x m)^2<2 at hh
 apply le_trans _ hh.le
 dsimp only [θ,K,F]
 field_simp [Qp.ne'];ring_nf
 rw [show exp (2:ℝ)=exp 1^2 by rw [←exp_nat_mul];norm_num];exact le_of_eq (by ring)
end
end SelfNormalized.MarkWindow
#print axioms SelfNormalized.MarkWindow.upper
