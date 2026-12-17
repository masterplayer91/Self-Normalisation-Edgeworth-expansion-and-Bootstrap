import FixedInversion

noncomputable section
namespace SelfNormalized.FixedDimension
open ShiftedInversion ProjectedSandwich MeasureTheory Real Set ProbabilityTheory
open scoped BigOperators

private theorem fixed_noise_shift {k:ℕ} (s:Fin k→Bool)(t:ShiftedInversion.V k)(σ b:ℝ)(x:ShiftedInversion.V k):
    noisy (freq k) (fun j (z:ShiftedInversion.V k)=>σ*z j) s t b x =
      (freq k).real {z | x+σ • z ∈ event s (fun j=>t j-b)} :=by
  unfold noisy
  apply congrArg (fun S=>(freq k).real S)
  ext u
  change (∀i,WildFourier.face _ _ _) ↔ (∀i,WildFourier.face _ _ _)
  apply forall_congr';intro j
  change WildFourier.face (s j) (t j) (x j+(σ*u j+b)) ↔ WildFourier.face (s j) (t j-b) (x j+σ*u j)
  cases s j <;> simp only [WildFourier.face,Bool.false_eq_true,↓reduceIte] <;> constructor <;> intro h <;> linarith

/-- Recover an unsmoothed orthant probability from a single fixed real tilt. The
reference density is frozen at the original threshold even on displaced tests. -/
theorem fixed_desmooth {k:ℕ} (P G : Measure (ShiftedInversion.V k)) [IsProbabilityMeasure P] [IsProbabilityMeasure G]
    (gm : ∀j,G.map (fun x=>x j)=gaussianReal 0 1) (g : ShiftedInversion.V k→ℝ) (hm : Measurable g) (hg : MemLp g 2 G)
    (t : ShiftedInversion.V k) (s : Fin k→Bool) (m:ℕ) {d σ H b:ℝ}
    (dp:0<d)(sp:0<σ)(h0:0≤H)(hh:H≤1+∑j,t j)(hp:0≤∑j,t j)(bp:0≤b)(kd:(k:ℝ)*d≤1/2)
    (im:Integrable (fun x=>exp (ShiftedInversion.dot 1 x)) P)
    (ig:Integrable (fun x=>g x*exp (ShiftedInversion.dot 1 x)) G)
    (fourier:(sqrt (2*π)*σ)⁻¹^k*(∫z,‖transform P (fun _=>1) id 1 (σ⁻¹ • z)-transform G g id 1 (σ⁻¹ • z)‖ ∂freq k) ≤ b*H^m) :
    let τ:=(k:ℝ)*σ^2/d^2
    |P.real (event s t) - ∫x in event s t,g x ∂G| ≤
      exp (σ^2*k/2)*(2^m*b)*((m.factorial:ℝ)*exp 1)+τ+
      sqrt (∫x,(g x)^2 ∂G)*(sqrt ((k:ℝ)*(4*(sqrt (2*π))⁻¹*d))+τ) :=by
  intro τ
  let B:=exp (σ^2*k/2)*(2^m*b)*((m.factorial:ℝ)*exp 1)
  let z:=fun j (x:ShiftedInversion.V k)=>σ*x j
  have rz(j):Measurable (z j):=measurable_const.mul (measurable_pi_apply j)
  have dr:=remove_noise P G (freq k) gm g hg z rz s t dp.le B
  have tau': (freq k).real {y | ∃ j,d < |z j y|}≤τ:=noise_tail dp
  have cut: sqrt (min 1 ((k:ℝ)*(2*(sqrt (2*π))⁻¹*(2*d))))≤sqrt ((k:ℝ)*(4*(sqrt (2*π))⁻¹*d)):=by
    apply sqrt_le_sqrt;apply (min_le_right _ _).trans_eq;ring
  apply le_trans (dr ?_)
  · exact add_le_add (add_le_add_left tau' _) (mul_le_mul_of_nonneg_left (add_le_add cut tau') (sqrt_nonneg _))
  intro b' hb
  have up:b'≤d:=by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    rcases hb with e|e <;> rw [e] <;> linarith
  have charge:H/2≤1+∑j,(t j-b'):=by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [kd,mul_le_mul_of_nonneg_left up (Nat.cast_nonneg k),hh,hp]
  have scale:(2:ℝ)^m*b*(H/2)^m=b*H^m:=by rw [div_pow];field_simp;ring
  have ref:=fixed_tilt_inversion P G (fun _=>1) g id id measurable_const hm (integrable_const 1)
    (hg.integrable (by norm_num)) measurable_id measurable_id (fun j=>t j-b') s m sp (by positivity : 0≤H/2)
    charge (show 0≤2^m*b by positivity) (by simpa using im) ig (by rwa [scale])
  let S:=event s (fun j=>t j-b')
  have mS:MeasurableSet S:=by
    simp only [S,event,setOf_forall];apply MeasurableSet.iInter;intro i
    cases s i
    · exact measurableSet_le measurable_const (measurable_pi_apply i)
    · exact measurableSet_lt measurable_const (measurable_pi_apply i)
  have p1:=smoothed_event_bandwidth sp P (fun _=>1) id measurable_const (integrable_const 1) measurable_id S mS
  have p2:=smoothed_event_bandwidth sp G g id hm (hg.integrable (by norm_num)) measurable_id S mS
  change |(∫x,noisy (freq k) (fun j (z:ShiftedInversion.V k)=>σ*z j) s t b' x ∂P)-(∫x,g x*noisy (freq k) (fun j (z:ShiftedInversion.V k)=>σ*z j) s t b' x ∂G)|≤B
  simp_rw [fixed_noise_shift]
  simp only [id_eq,one_mul,S] at p1 p2
  rw [p1,p2]
  exact ref
end SelfNormalized.FixedDimension
