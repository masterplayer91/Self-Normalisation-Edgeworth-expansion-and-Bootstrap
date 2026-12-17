import MovingResponsePrices
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification OrdinaryCLT EmpiricalPrice EmpiricalGaussian
variable {Ω:Type*}[MeasurableSpace Ω]{p:ℕ}
def upperDelta (μ:Measure Ω)(X B:Ω→Vec p):Entries p:=secondRow μ B-secondRow μ X
def upperThirdDelta (μ:Measure Ω)(X B:Ω→Vec p):Tensor3 p:=thirdRow μ B-thirdRow μ X

theorem raw_response_summary_uniform {T K U:ℝ}(tp:0≤T)(kp:0<K):
    ∃J:ℝ,0<J ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(r:Ω→ℝ)(mx:Measurable X)
    (mr:Measurable r){h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)(diag:∀j,∫w,(X w j)^2 ∂μ=1)
    (t:Vec p)(bd:∀j,|t j|≤T),
    let B:=rawScore X t h;let β:=h^2*(∫z,r z^4 ∂μ);let s:=∫z,r z^3 ∂μ
    β≤1→(∀i j,|upperDelta μ X B i j+h*rawCovPrice μ X t i j|≤J*β) ∧
    ‖upperDelta μ X B‖^2≤J*β ∧ h*s*‖upperDelta μ X B‖≤J*β ∧ h*‖upperThirdDelta μ X B‖≤J*β:=by
  obtain ⟨C,c0,est⟩:=raw_score_covariance_uniform (p:=p) (U:=U) tp kp
  obtain ⟨D,dp,tab⟩:=matrix_response (p:=p) c0 tp kp
  refine ⟨max C D,dp.trans_le (le_max_right ..),?_⟩
  intro Ω _ μ _ X r mx mr h hp rx cap e2 mean diag t bd B β s bs
  obtain ⟨ir,sp,b0,cs,sx⟩:=radial_prices μ X r mx mr hp kp rx cap e2
  obtain ⟨_,cv,sk⟩:=est μ X r mx mr hp rx cap e2 mean diag t bd
  have comp(i j k):|thirdRow μ X i j k|≤s:=
    (norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans sx))
  have ca(i j):|rawCovPrice μ X t i j|≤T*s:=by
    unfold rawCovPrice;apply (abs_add ..).trans;simp only [abs_mul,abs_div,abs_of_pos (by norm_num:0<(2:ℝ))]
    have a:=mul_le_mul (div_le_div_of_nonneg_right (bd j) (by norm_num:0≤(2:ℝ))) (comp i j j) (abs_nonneg _) (by positivity:0≤T/2)
    have d:=mul_le_mul (div_le_div_of_nonneg_right (bd i) (by norm_num:0≤(2:ℝ))) (comp j i i) (abs_nonneg _) (by positivity:0≤T/2)
    linarith only [a,d]
  have ss:=tab (upperDelta μ X B) (rawCovPrice μ X t) (upperThirdDelta μ X B) hp sp b0 bs cs cv ca sk
  have cd:C*β≤max C D*β:=mul_le_mul_of_nonneg_right (le_max_left ..) b0
  have dd:D*β≤max C D*β:=mul_le_mul_of_nonneg_right (le_max_right ..) b0
  exact ⟨fun i j=>(cv i j).trans cd,ss.1.trans dd,ss.2.1.trans dd,ss.2.2.trans dd⟩


theorem raw_response_summary {T K U:ℝ}(tp:0≤T)(kp:0<K):
    ∃J:ℝ,0<J ∧ ∀(μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(r:Ω→ℝ)(mx:Measurable X)
    (mr:Measurable r){h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)(diag:∀j,∫w,(X w j)^2 ∂μ=1)
    (t:Vec p)(bd:∀j,|t j|≤T),
    let B:=rawScore X t h;let β:=h^2*(∫z,r z^4 ∂μ);let s:=∫z,r z^3 ∂μ
    β≤1→(∀i j,|upperDelta μ X B i j+h*rawCovPrice μ X t i j|≤J*β) ∧
    ‖upperDelta μ X B‖^2≤J*β ∧ h*s*‖upperDelta μ X B‖≤J*β ∧ h*‖upperThirdDelta μ X B‖≤J*β:=by
  obtain ⟨J,jp,run⟩:=raw_response_summary_uniform (p:=p) (U:=U) tp kp
  exact ⟨J,jp,fun μ _=>run μ⟩

theorem fitted_response_summary_uniform (p:ℕ)(b:Bool){κ Λ η A W H K U:ℝ}
    (kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(k0:0<K):
    ∃J:ℝ,0<J ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)(mx:Measurable X)
    (mr:Measurable r){h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)
    {S:Entries (p+1)}{a:ℝ}{T:Tensor3 (p+1)},‖T‖≤h*(∫w,r w^3 ∂μ)→
    let q:Whole (p+1):=(((S,a),T),(0,h))
    q∈faceCenters (p+1) κ Λ η A W H →
    let B:=correctedScore μ X h q b;let Q:=baseScore μ X h S a
    let β:=h^2*(∫z,r z^4 ∂μ);let s:=∫z,r z^3 ∂μ
    β≤1→(∀j,∫w,B w j ∂μ=0) ∧ (∀i j,|upperDelta μ X B i j+h*covFirst μ X Q i j|≤J*β) ∧
    ‖upperDelta μ X B‖^2≤J*β ∧ h*s*‖upperDelta μ X B‖≤J*β ∧ h*‖upperThirdDelta μ X B‖≤J*β:=by
  obtain ⟨C,c0,est⟩:=corrected_row_covariance_uniform p b (A:=A) (W:=W) (H:=H) (U:=U) kp Lp ep eu k0
  obtain ⟨D,d0,pc⟩:=base_price_bound_uniform p b (A:=A) (W:=W) (H:=H) kp Lp ep eu k0.le
  obtain ⟨J,jp,tab⟩:=matrix_response (p:=p+1) c0 d0 k0
  refine ⟨max C J,jp.trans_le (le_max_right ..),?_⟩
  intro Ω _ μ _ X r mx mr h hp rx cap e2 mean S a T tc q good B Q β s bs
  obtain ⟨ir,sp,b0,cs,sx⟩:=radial_prices μ X r mx mr hp k0 rx cap e2
  obtain ⟨cen,cv,sk⟩:=est μ X r mx mr hp rx cap e2 mean tc good
  have ca:=pc μ X r mx hp rx ir e2 mean good
  have ss:=tab (upperDelta μ X B) (covFirst μ X Q) (upperThirdDelta μ X B) hp sp b0 bs cs
    (fun i j=>(cv i j).trans_eq (mul_assoc ..)) ca (fun i j k=>(sk i j k).trans_eq (mul_assoc ..))
  have cd:C*β≤max C J*β:=mul_le_mul_of_nonneg_right (le_max_left ..) b0
  have dd:J*β≤max C J*β:=mul_le_mul_of_nonneg_right (le_max_right ..) b0
  exact ⟨cen,fun i j=>((cv i j).trans_eq (mul_assoc ..)).trans cd,ss.1.trans dd,ss.2.1.trans dd,ss.2.2.trans dd⟩

theorem fitted_response_summary (p:ℕ)(b:Bool){κ Λ η A W H K U:ℝ}
    (kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(k0:0<K):
    ∃J:ℝ,0<J ∧ ∀(μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)(mx:Measurable X)
    (mr:Measurable r){h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)
    {S:Entries (p+1)}{a:ℝ}{T:Tensor3 (p+1)},‖T‖≤h*(∫w,r w^3 ∂μ)→
    let q:Whole (p+1):=(((S,a),T),(0,h))
    q∈faceCenters (p+1) κ Λ η A W H →
    let B:=correctedScore μ X h q b;let Q:=baseScore μ X h S a
    let β:=h^2*(∫z,r z^4 ∂μ);let s:=∫z,r z^3 ∂μ
    β≤1→(∀j,∫w,B w j ∂μ=0) ∧ (∀i j,|upperDelta μ X B i j+h*covFirst μ X Q i j|≤J*β) ∧
    ‖upperDelta μ X B‖^2≤J*β ∧ h*s*‖upperDelta μ X B‖≤J*β ∧ h*‖upperThirdDelta μ X B‖≤J*β:=by
  obtain ⟨J,jp,run⟩:=fitted_response_summary_uniform p b (A:=A) (W:=W) (H:=H) (U:=U) kp Lp ep eu k0
  exact ⟨J,jp,fun μ _=>run μ⟩

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.fitted_response_summary
#print axioms SelfNormalized.EmpiricalReservoir.raw_response_summary
