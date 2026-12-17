import SelfNormalized.Section837Fitted
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open Base
set_option maxHeartbeats 8000000
variable {B K M κ η c L : ℝ}

theorem array_design (mn : 0 ≤ M) (kp : 0 < K) (ep : 0 < η) (eu : η < 1)
    (cn : 0 ≤ c) (lb : 1 ≤ L) (bt : 1 ≤ B) :
    ∃ H V Z : ℝ, 0 < H ∧ 0 ≤ V ∧ 0 < Z ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p]
      (Q : ProbabilityMeasure (Fin p → ℝ)) (ν : ProbabilityMeasure ℝ),
      dataClass Q M κ K → boundedWeights ν B →
    let D := logSize n p
    let R := D^3/n
    let r := D^3/(n:ℝ)^2
    ∃ G : Set (Rows n p), (sample Q n).real G ≤ Z*R ∧
    ∀ x ∉ G, x ∉ originalBad M D ∧
    ∃ E : Set (Fin n → ℝ), (sample ν n).real E ≤ 22*R ∧
    ∀ (F : Matrix (Fin p) (Fin p) ℝ) (s l : ℝ),
      (∀ i j,(∑ t,F i t*F j t)=correl Q i j) →
      η ≤ gaussianMaxCDF F s → gaussianMaxCDF F s ≤ 1-η →
      s-l ≤ c/√(logSize 1 p) → l ≤ s →
    ∀ (w : Weights (Triple p) p) (U : ℝ), 0 ≤ U →
    let ω := jointWeights F l L U w
    let b := bill R H r ω x
    let d := feeCol r b x
    let I := ordinarySet (schedule L 10) d
    R ≤ b ∧ (∑ j,ω j) ≤ paddedCost K η c L U+6 ∧
    (∀ j,tensorWeight w j ≤ ω j) ∧
    (b ≤ singletonLimit L →
    ∀ y, (y=x ∨ ∃ v ∉ E, y=draw x v) →
      Controlled ν x y I l (V*b) D B (jointCoef M B) ∧
      (∀ j t, D^2*(crossTotal (centered y) j t/n-correl Q j t)^2 ≤
        productsCoef B M*(colRisk D x j+colRisk D x t))) := by
  obtain ⟨tp,tu,_⟩ := singleton_bounds lb
  obtain ⟨H,V,Z,hp,vn,zp,rule⟩ := uniform_arrays (κ:=κ) mn kp ep eu cn tp tu bt
  refine ⟨H,V,Z+(9+M),hp,vn,by positivity,?_⟩
  intro n p _ _ Q ν law wt D R r
  have dd : 1 ≤ D := logSize_ge_one n p
  have dp := zero_lt_one.trans_le dd
  have rp : 0 ≤ R := by unfold R;positivity
  have ln := zero_le_one.trans lb
  obtain ⟨G,bad,hg⟩ := rule n p Q ν law wt
  refine ⟨G ∪ originalBad M D,(measureReal_union_le ..).trans ?_,?_⟩
  · rw [add_mul]
    refine add_le_add bad ((original_prob law mn).trans ?_)
    unfold R
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ dd)) (by positivity)
  intro x hx
  obtain ⟨E,be,fe⟩ := hg x (fun z => hx (Or.inl z))
  refine ⟨fun z => hx (Or.inr z),E,be,?_⟩
  intro F s l fac lo hi short ls w U un ω b d I
  obtain ⟨low,ow,dom,mass⟩ := joint_weights w law fac kp ep eu cn lo hi short ls ln un
  have rb : R ≤ b := (fees (by unfold r;positivity : 0 ≤ r) hp.le rp
    (cover_nn (padded_nn F l) un)
    (fun k => show 0 ≤ schedule L 10 k by unfold schedule;positivity)
    mass dom (le_refl b)).1
  refine ⟨rb,mass,ow,?_⟩
  intro small y hy
  obtain ⟨cov,_,tests⟩ := fe y hy
  have sp : 0 < schedule L 10 1 := by have := zero_lt_one.trans_le lb;unfold schedule;positivity
  exact ⟨tests F s l fac lo hi short ls ω I low
    (fun _ j => deletion_threshold sp small j),cov⟩

/-- This is a reduction, with the remaining intersection and level hypotheses
written explicitly. The inequalities for the population statistic and its
random strip are kept on the right hand side. -/
theorem coverage_reduction (mn : 0 ≤ M) (kp : 0 < K) (ep : 0 < η) (eu : η < 1)
    (cn : 0 ≤ c) (lb : 1 ≤ L) (bt : 1 ≤ B) (cl : jointCoef M B < L) :
    ∃ H V Z₀ : ℝ, 0 < H ∧ 0 ≤ V ∧ 0 < Z₀ ∧
    ∀ (k m p : ℕ) [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]
      (P : ProbabilityMeasure (Fin p → ℝ)) (ν : ProbabilityMeasure ℝ)
      (F : Matrix (Fin p) (Fin p) ℝ) (γ a s f l r₀ r₁ D₁ U h₀ q A B₀ L₀ δ : ℝ),
    dataClass P M κ K → boundedWeights ν B → (∫ z,z^3 ∂(ν:Measure ℝ)) = 1 →
    (∀ i j,(∑ t,F i t*F j t)=correl P i j) →
    η ≤ gaussianMaxCDF F s → gaussianMaxCDF F s ≤ 1-η →
    s-l ≤ c/√(logSize 1 p) → l ≤ s →
    0 ≤ U → 0 ≤ q → 0 < h₀ → 0 < f → 0 < A → 0 ≤ B₀ → 0 ≤ L₀ →
    0 < δ → δ ≤ singletonLimit L →
    let n := k+m
    let D := logSize n p
    let R := D^3/n
    R ≤ 1 → 1 ≤ D₁ → 1+|s| ≤ L₀*√D₁ →
    calibrationLevel n P F s f⁻¹ = a →
    ∀ (rn : 0 < r₀) (_rd : r₀ ≤ D) (rn₁ : 0 < r₁) (_rd₁ : r₁ ≤ D₁)
      (size : mass (linearArray n P F s f⁻¹) ≤ √r₁),
    let W := responseWeights n P F s r₀
    let W₁ := fittedWeights n P F s f⁻¹ r₁ rn₁ size
    let S := responseScale n P F s r₀
    let g := responseScale n P F s r₁*r₁/f
    let α := f⁻¹*S
    α^2*r₀ ≤ A → g ≤ B₀*√D₁ →
    let ω := jointWeights F l L U W
    let b := bill (m:=n) R H (D^3/(n:ℝ)^2) ω
    let charge := recenterPrice K η c L U V (q+S*translationCost B)
    let u := fun x => 7*(charge*b x)/f
    let d := √(r₁/(n:ℝ))
    let τ := fourth ν
    let Y := scoreFn (P:Measure (Fin p → ℝ)) τ d W₁.forms.quad W₁.forms.cube W₁.forms.envelope W₁.lin
    let Z := fun x : Rows n p => maximum .upper x + g*empirical Y x
    let width := fun x => W₁.radius n D₁ M τ B₀ L₀ d Y (halves k m x).1 +
                          W₁.radius n D₁ M τ B₀ L₀ d Y (halves k m x).2
    let μ := Base.sample P n
    let cov := fun x (y : Rows n p) => ∀ j t,
      D^2*(crossTotal (centered y) j t/n-correl P j t)^2 ≤
        productsCoef B M*(colRisk D x j+colRisk D x t)
    (∀ x ∉ originalBad M D, R ≤ b x → b x < δ → cov x x →
      ∃ h : ℝ, 0 ≤ h ∧ 3*h ≤ 2*f*(s-l) ∧ |s|+h/f ≤ h₀ ∧
        f*(6*√(markCharge B A*b x/D)) ≤ h/2 ∧
        let t := tCorrection P F x s f⁻¹ ν
        let u₀ := gaussianMaxCDF F s + gCorrection P F x s
        let N := fun v => f*impulse W r₀ α x v
        let test := fun y ξ z v => IntersectionEstimate ν F y ξ
          (halfWidth D (jointCoef M B) h₀ h f (b x) x)
          (feeCol (D^3/(n:ℝ)^2) (b x) x) (lastIndex (rate n p)) l z L U v (q*b x)
        Scale γ a f u₀ t (charge*b x) h ∧
        (∀ j : ℝ, |j| ≤ h → test x (fun _ => 0) (s+j/f) (u₀+j)) ∧
        (∀ v ∉ refitOut x D B, cov x (draw x v) → |N v| ≤ h/2 →
          ∀ j : ℝ, |j| ≤ h →
            test (draw x v) (fun _ => 0) (s+j/f)
              (gaussianMaxCDF F s+gCorrection P F (draw x v) s+j)) ∧
        (∀ j : ℝ, |j| ≤ h → test x (fun v => N v/f) (s+j/f) (u₀+j+t))) →
    |μ.real {x | wildDouble ν .upper x γ a} - a| ≤
      ((6*M+M)*(r₁^2/n) + (Z₀+(1+(paddedCost K η c L U+6)*colConst H 0 M)/δ)*R +
        μ.real (closeBand Z (fun x => width x + u x) s)) +
      |μ.real {x | Z x ≤ s} - a| := by
  obtain ⟨H,V,Z₀,hp,vn,zp,design⟩ :=
    array_design (κ:=κ) mn kp ep eu cn lb bt
  refine ⟨H,V,Z₀,hp,vn,zp,?_⟩
  intro k m p _ _ _ _ P ν F γ a s f l r₀ r₁ D₁ U h₀ q A B₀ L₀ δ law wt match3 fac
    lo hi short ls un qn ap fp apos bn ln dp ds n D R small dd₁ sl root rn rd rn₁ rd₁ size
    W W₁ S g α aa gb ω b charge u d τ Y Z width μ cov tests
  obtain ⟨G,bad,control⟩ := design n p P ν law wt
  let G' := G ∪ {x | δ ≤ b x}
  have bad' : μ.real G' ≤ (Z₀+(1+(paddedCost K η c L U+6)*colConst H 0 M)/δ)*R := by
    rw [add_mul]
    exact (measureReal_union_le ..).trans (add_le_add bad
      (over_budget W law fac kp ep eu cn lo hi short ls mn hp.le lb un small dp))
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add le_rfl bad') le_rfl) le_rfl)
  refine calibrated_transfer (k:=k) (m:=m) law mn bn ln dd₁ rn₁ rd₁ sl ν
    G' u γ a f fp size gb root ?_
  intro x hx
  obtain ⟨good,E,be,des⟩ := control x (fun t => hx (Or.inl t))
  obtain ⟨rb,_,_,constraints⟩ := des F s l fac lo hi short ls W U un
  have cheap : b x < δ := lt_of_not_ge (fun t => hx (Or.inr t))
  have bl := cheap.le.trans ds
  have col := constraints bl
  obtain ⟨h,hn,room,ta,h0,sc,direct,refit,shift⟩ :=
    tests x good rb cheap (col x (Or.inl rfl)).2
  have same : (fun v => f*impulse W₁ r₁ (f⁻¹*responseScale n P F s r₁) x v) =
      (fun v => f*impulse W r₀ α x v) := by
    funext v
    rw [← displacement_eq W₁ (fitted_response rn₁ size x f⁻¹)]
    exact congrArg (fun a => f*a) (displacement_eq W (effective_match rn f⁻¹ s x P F) v)
  refine ⟨charge*b x,h,?_,sc,?_⟩
  · rw [same]
    refine fitted_trials law fac kp ep eu cn lo hi short ls wt match3 fp hn room ap ta
      lb cl un hp.le vn qn E good rn rd aa apos rb bl h0 be
      (fun y hy => (col y hy).1) direct ?_ shift
    intro v hv ev
    exact refit v ev (col _ (Or.inr ⟨v,hv,rfl⟩)).2
  · unfold u
    rw [mul_div_cancel₀ _ fp.ne']

#print axioms coverage_reduction
end OrdinaryWildThreeHalves.Calibration.Endpoints
