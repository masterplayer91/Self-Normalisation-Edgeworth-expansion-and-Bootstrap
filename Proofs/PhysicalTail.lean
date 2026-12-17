import CompensatedMark
import TiltedHalf
open MeasureTheory Set Real Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.PhysicalTail
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CutProjection SelfNormalized.ScalarMarked
set_option maxHeartbeats 700000

/-- For the actually truncated numerator and squares, the assigned-half mark probability
under the original iid rows. Both the real Laplace factors and the complementary-half
concentration are proved from the row assumptions, including at zero skew. -/
theorem one_half {q M A:ℝ} (hq:3≤q) (hm:0≤M) (a1:1≤A) (s:ℕ) (hs:2≤s) :
    ∀ᶠ D:ℝ in atTop,∀ {p n k l:ℕ} (P:RowLaw p) (j:Fin p) (h a t K L b:ℝ) (sym:Bool)
      {bC ρ₀ ρ:ℝ}, 0<n → 0<p → k+l≤n → 0<l → 0<h → 0<a → a*K≤L →
    momentBound P q M → standardRows P → 0<bC → 0≤ρ₀ → 0≤ρ → ρ<1 → projectedGap P 1 bC ρ₀ →
    (sym=true → q≤4 ∧ ∀ i j l,(∫ z:Vec p,z i*z j*z l ∂(P:Measure _))=0) →
    tailScale n p q≤exp (1-D) → (sym=false → (wScale n p)^s≤exp (1-D)) →
    let τ := (D*paperX n p)⁻¹
    let α:=h*a
    let β:= -(h^2)*a*t/2
    0<τ →
    |α|≤A*D^(3/2:ℝ)*paperX n p →
    (∀u∈({0,L,-L}:Set ℝ),|β+u*h^2|≤A*D^(5/2:ℝ)*(paperX n p)^2) →
    ρ₀+2*exp (2*exponentBound {j} τ (fun _=>α) (fun _=>β))*
      firstMomentBound {j} M (fun _=>α) (fun _=>β)+2*(M/τ^q)≤ρ →
    let f:=cutPhase {j} τ (fun _=>h) (fun _=> -(h^2)*t/2)
    let g:=cutPhase {j} τ (fun _=>0) (fun _=>h^2)
    let N:=bC^2/h^2
    let c:=(l:ℝ)*((1-ρ^2)/8)/N
    let U:=exp (1/2)*((sqrt (2*π))⁻¹*((1/a)*sqrt (π/c))+exp (-c*N))
    ((array (P:Measure _) k).prod (array (P:Measure _) l)).real
      {z | b≤|rowsum g z.1| ∧ t-K*|rowsum g z.1|≤rowsum f z.1+rowsum f z.2} ≤
      8*((1-exp (-1))⁻¹*U)*exp (-((L-a*K)*b))*exp ((k+l:ℕ)*(α^2/2)-a*t) := by
  filter_upwards [ScalarNormalizer.source hq hm a1 s hs] with D norm
  intro p n k l P j h a t K L b sym bC ρ₀ ρ hn hp kl hl hh ap scale mom std hb hρ₀ hρ0 hρ gap zero tail cubic τ α β ht na nb bud f g N c U
  have fm : Measurable f := cutPhase_measurable ..
  have gm : Measurable g := cutPhase_measurable ..
  have ff (y:Vec p) : a*f y=cutPhase {j} τ (fun _=>α) (fun _=>β) y := by
    simp only [f,α,β,cutPhase,Finset.sum_singleton];ring
  have idn : (fun y:Vec p=>a*f y)=cutPhase {j} τ (fun _=>α) (fun _=>β) := funext ff
  let C:=exponentBound {j} τ (fun _=>α) (fun _=>β)
  have cp : 0≤C := by simp only [C,exponentBound,Finset.sum_singleton];positivity
  have bound (y:Vec p) : |a*f y|≤C := by rw [ff];exact cutPhase_bounded {j} ht.le _ _ y
  have zeroB : (∫ y,exp (a*f y-α^2/2) ∂(P:Measure _))^l≤2 := by
    simp_rw [ff]
    exact norm P j α β sym hn hp (by omega) mom std zero tail cubic na (by simpa using nb 0 (by simp))
  have shift (u:ℝ) (hu:u∈({L,-L}:Set ℝ)) :
      (∫ y,exp (a*f y+u*g y-α^2/2) ∂(P:Measure _))^k≤2 := by
    have identity (y:Vec p) : a*f y+u*g y=cutPhase {j} τ (fun _=>α) (fun _=>β+u*h^2) y := by
      simp only [f,g,α,β,cutPhase,Finset.sum_singleton];ring
    simp_rw [identity]
    exact norm P j α (β+u*h^2) sym hn hp (by omega) mom std zero tail cubic na (nb u (Or.inr hu))
  let μ:Measure (Vec p):=P
  let ν:=μ.withDensity (fun y=>ENNReal.ofReal (likelihood μ (fun y=>a*f y) y))
  have it : IsProbabilityMeasure ν := (normalized_tilt μ _ (measurable_const.mul fm) C cp bound).2.2.2.1
  letI := it
  letI : IsProbabilityMeasure (array ν l) := Measure.pi.instIsProbabilityMeasure _
  have win (v:ℝ) : (array ν l).real {z|v≤rowsum f z ∧ rowsum f z≤v+1/a} ≤ U := by
    have sub : {z:Fin l→Vec p | v≤rowsum f z ∧ rowsum f z≤v+1/a}⊆{z| |rowsum f z-v|≤1/a} := by
      intro z hz;obtain ⟨lo,hi⟩:=hz;change |rowsum f z-v|≤1/a
      rw [abs_of_nonneg (by linarith : 0≤rowsum f z-v)];linarith
    apply (measureReal_mono (μ:=array ν l) sub).trans
    have H:=TiltedHalf.interval P j hl mom (by linarith) ht hb hρ₀ hρ0 hρ gap hh a t v (1/a) (by positivity) bud
    change ((Measure.pi fun _:Fin l=>(P:Measure _).withDensity (fun y=>ENNReal.ofReal (likelihood μ (cutPhase {j} τ (fun _=>α) (fun _=>β)) y)))).real {z | |rowsum f z-v|≤1/a}≤U at H
    simpa only [ν,idn] using H
  have up:0≤U := by dsimp only [U];positivity
  exact compensated_original μ f g fm gm ap up scale cp bound (cutPhase_bounded {j} ht.le _ _) k l t b (α^2/2) win zeroB shift
end SelfNormalized.PhysicalTail
end
