import PairedRowTransform
import SignedExponential
open MeasureTheory Real Complex
noncomputable section
namespace SelfNormalized.EmpiricalCube

/-- The branch of the logarithm is justified directly from the single-row
Taylor remainder. -/
theorem log_from_row_jet {m b:ℂ} {r D:ℝ}
    (err:‖m-(1+b)‖≤r)(normb:‖b‖+r≤D)(small:D≤1/2) :
    m≠0 ∧ ‖Complex.log m-b‖≤r+D^2:=by
  let v:=m-1
  have er:‖v-b‖≤r:=by rw [show v-b=m-(1+b) by dsimp [v];ring];exact err
  have dv:‖v‖≤D:=by linarith only [er,normb,norm_le_insert' v b]
  have vs:‖v‖≤1/2:=dv.trans small
  have l:‖Complex.log (1+v)-v‖≤D^2:=by
    apply (Complex.norm_log_one_add_sub_self_le (by linarith : ‖v‖<1)).trans
    have inv:(1-‖v‖)⁻¹≤2:=(inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num;linarith)
    calc _ ≤ ‖v‖^2 * (2:ℝ)/2 := by gcongr
         _ = ‖v‖^2 := by ring
         _ ≤ _ :=pow_le_pow_left₀ (norm_nonneg _) dv 2
  have e:1+v=m:=by dsimp [v];ring
  rw [e] at l
  constructor
  · intro hm
    have hv:‖v‖=1:=by simp [v,hm]
    linarith
  · linarith only [norm_sub_le_norm_sub_add_norm_sub (Complex.log m) v b,l,er]

/-- Two *actual* iid transforms of opposite orientations. Averaging removes
the entire odd correction before taking any absolute value. -/
theorem paired_powers {mpv mmv b k:ℂ} {r:ℝ} (n:ℕ)
    (p:‖mpv-(1+b+k)‖≤r)(q:‖mmv-(1+b-k)‖≤r) :
    let D:=‖b‖+‖k‖+r
    let α:=r+D^2
    D≤1/2 → (n:ℝ)*α≤1 → (n:ℝ)*‖k‖≤1 →
    ‖(mpv^n+mmv^n)/2-Complex.exp ((n:ℂ)*b)‖ ≤
      Real.exp ((n:ℂ)*b).re*(2*Real.exp 1*((n:ℝ)*α)+((n:ℝ)*‖k‖)^2):=by
  intro D α ds as ks
  obtain ⟨mp,lp⟩:=log_from_row_jet (m:=mpv) (b:=b+k) (D:=D)
    (by simpa only [add_assoc] using p) (add_le_add_right (norm_add_le b k) _) ds
  obtain ⟨mm,lm⟩:=log_from_row_jet (m:=mmv) (b:=b-k) (D:=D)
    (by simpa only [sub_eq_add_neg,add_assoc] using q) (add_le_add_right (norm_sub_le b k) _) ds
  let G:=(n:ℂ)*b
  let K:=(n:ℂ)*k
  have kn:‖K‖=(n:ℝ)*‖k‖:=by dsimp [K];rw [norm_mul,Complex.norm_natCast]
  have P:=ProjectionDisk.adaptive_row_nfold n mpv (b+k) G K mp (by dsimp [G,K];ring) lp as (kn.trans_le ks)
  have Q:=ProjectionDisk.adaptive_row_nfold n mmv (b-k) G (-K) mm (by dsimp [G,K];ring) lm as (by rw [norm_neg];exact kn.trans_le ks)
  let X:=mpv^n-Complex.exp G*(1+K)
  let Y:=mmv^n-Complex.exp G*(1+-K)
  have eq:(mpv^n+mmv^n)/2-Complex.exp G=(X+Y)/2:=by dsimp [X,Y];ring
  rw [eq,norm_div,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  have tri:=norm_add_le X Y
  rw [norm_neg,kn] at Q;rw [kn] at P
  change ‖X‖≤_ at P
  change ‖Y‖≤_ at Q
  change ‖X+Y‖/2≤Real.exp G.re*(2*Real.exp 1*((n:ℝ)*α)+((n:ℝ)*‖k‖)^2)
  dsimp only [α] at *
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  exact (tri.trans (add_le_add P Q)).trans_eq (by ring)

/-- Central-frequency parity for a genuine row law with a radial bound
t. No vanishing skewness or symmetry of the row distribution is required. -/
theorem paired_population_power {Ω} [MeasurableSpace Ω] (μ:Measure Ω)[IsProbabilityMeasure μ]
    (U V:Ω→ℂ)(t:Ω→ℝ)(um:Measurable U)(vm:Measurable V)(ti:Integrable (fun x=>t x^4) μ)
    {K B H:ℝ}(kp:0≤K)(hp:0≤H)(tp:∀ᵐx ∂μ,0≤t x)(tb:∀ᵐx ∂μ,t x≤B)
    (ub:∀ᵐx ∂μ,‖U x‖≤K*t x)(vb:∀ᵐx ∂μ,‖V x‖≤K*(t x)^2)
    (re:∀ᵐx ∂μ,(U x+V x).re≤H ∧ (-U x+V x).re≤H) (n:ℕ) :
    let b:=∫x,V x+(U x)^2/2 ∂μ
    let k:=∫x,U x+U x*V x+(U x)^3/6 ∂μ
    let r:=rowRemainder B H K*(∫x,t x^4 ∂μ)
    let D:=‖b‖+‖k‖+r
    let α:=r+D^2
    D≤1/2 → (n:ℝ)*α≤1 → (n:ℝ)*‖k‖≤1 →
    ‖((∫x,Complex.exp (U x+V x) ∂μ)^n+(∫x,Complex.exp (-U x+V x) ∂μ)^n)/2-
       Complex.exp ((n:ℂ)*b)‖ ≤
      Real.exp ((n:ℂ)*b).re*(2*Real.exp 1*((n:ℝ)*α)+((n:ℝ)*‖k‖)^2):=by
  intro b k r D α ds hα hk
  have row:=paired_population_jet μ U V t um vm ti kp hp tp tb ub vb re
  have P:=row 1 (Or.inl rfl)
  have Q:=row (-1) (Or.inr rfl)
  simp only [ofReal_one,one_mul] at P
  simp only [ofReal_neg,ofReal_one,neg_one_mul,←sub_eq_add_neg] at Q
  exact paired_powers n P Q ds hα hk

#print axioms paired_population_power
end SelfNormalized.EmpiricalCube
