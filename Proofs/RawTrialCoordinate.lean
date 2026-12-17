import RawTrialModel
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification ShiftedInversion
open PolynomialBandShift (Frame)

theorem model_trial_crossing (p:ℕ){B M U b ρ κ K T:ℝ}(tp:0≤T)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V p)(r:Ω→ℝ)(A:Matrix (Fin p) (Fin p) ℝ){q:ℕ}(F:Frame p q 2){β:ℝ},
    RawTrialModel (n:=n) μ X r A F B M U b ρ κ K β→∀(j:Fin p)(sg t:ℝ),|sg|=1→|t|≤T→
    let h:=(sqrt (n:ℝ))⁻¹
    (Measure.pi (fun _:Fin n=>μ)).real (rawFaceSet h sg t (fun y=>X y j) ∆ affineFaceSet h sg t (fun y=>X y j))≤C*β:=by
  obtain ⟨C,cp,u⟩:=full_trial_crossing (b:=2*b) (by positivity) r0 r1
  let H:=(p:ℝ)^2*T
  have hpos:0≤H:=by dsimp [H];positivity
  refine ⟨4+2*C*(T+8),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((2*H)^2),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4*b)] with n n2 nH nb
  intro Ω _ μ _ X r A q F β z j sg t sg1 tT h
  let m:=n/2;let l:=n-m
  have npos:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have np:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  have hh:0<h:=inv_pos.mpr (sqrt_pos.mpr npos)
  obtain ⟨mn,m0,l0,nh,ms,ls,nib⟩:=within_half n2
  change m+l=n at mn
  change (m:ℝ)⁻¹+(l:ℝ)⁻¹≤8*(n:ℝ)⁻¹ at nib
  have mnR:(m:ℝ)+l=(n:ℝ):=by exact_mod_cast mn
  have small:h*((p:ℝ)^2*T)≤1/2:=by
    have h1:2*H≤sqrt (n:ℝ):=le_sqrt_of_sq_le nH
    change (sqrt (n:ℝ))⁻¹*H≤1/2;rw [←div_eq_inv_mul,div_le_iff₀ (sqrt_pos.mpr npos)];linarith
  have g:=interval_model_gap μ X r A F z j sg1 tT small
  have gx(v:ℝ)(lo:2*b≤|v|)(hi:|v|≤(n:ℝ)^2):‖Cramer.phi μ (fun y=>v*trialRow h sg t (fun y=>X y j) y)‖≤ρ:=by
    apply g v lo (hi.trans _);unfold maxFreq
    rw [←rpow_natCast];apply rpow_le_rpow_of_exponent_le np;push_cast;linarith [(Nat.cast_nonneg p:0≤(p:ℝ))]
  have nD: 2*(2*b)≤(n:ℝ)^2:=by nlinarith only [nb,mul_le_mul_of_nonneg_left np npos.le]
  have mj:(m:ℝ)^2≤2*(n:ℝ)^2:=by
    have k:(m:ℝ)≤(n:ℝ):=by exact_mod_cast (show m≤n by omega)
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg m:0≤(m:ℝ)) k 2,sq_nonneg (n:ℝ)]
  have lj:(l:ℝ)^2≤2*(n:ℝ)^2:=by
    have k:(l:ℝ)≤(n:ℝ):=by exact_mod_cast (show l≤n by omega)
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg l:0≤(l:ℝ)) k 2,sq_nonneg (n:ℝ)]
  obtain ⟨yi,yc⟩:=squareMark_i μ X (A*A.transpose) z.xm z.fourth z.centered z.gram
  let row:=fun y=>X y j
  have four:MemLp (fun x=>row x^2-1) 2 μ:=by simpa [markRows,z.diag,pow_two,row] using yi (slot p (.inl (j,j)))
  have cent:(∫x,row x^2-1 ∂μ)=0:=by simpa [markRows,z.diag,pow_two,row] using yc (slot p (.inl (j,j)))
  let v:=h^4*(n:ℝ)*(∫x,(row x^2-1)^2 ∂μ)
  have vb:v≤β:=by
    have ir:Integrable (fun x=>(h*r x)^4) μ:=by
      apply (integrable_const (μ:=μ) (B^4)).mono' (by exact ((z.rm.const_mul h).pow_const 4).aestronglyMeasurable)
      exact ae_of_all _ fun x=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];apply pow_le_pow_left₀ (mul_nonneg hh.le (zero_le_one.trans (z.envelope x).1)) (z.envelope x).2.1
    have pw(x):h^4*(row x^2-1)^2≤(h*r x)^4:=by
      have px:=z.envelope x
      have sj:|row x|≤r x:= (norm_le_pi_norm (X x) j).trans px.2.2
      have sj2:row x^2≤(r x)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) sj 2
      have rr:1≤r x^2:=by nlinarith only [px.1,sq_nonneg (r x-1)]
      have ab:|row x^2-1|≤r x^2:=abs_le.mpr ⟨by linarith [sq_nonneg (row x)],by linarith⟩
      have h4: (row x^2-1)^2≤(r x)^4:=by
        have h':=pow_le_pow_left₀ (abs_nonneg _) ab 2;rw [sq_abs,←pow_mul] at h';exact h'
      rw [mul_pow];exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have e:=integral_mono (four.integrable_sq.const_mul (h^4)) ir pw;rw [integral_const_mul] at e
    exact (show v=(n:ℝ)*(h^4*∫x,(row x^2-1)^2 ∂μ) by dsimp [v];ring).le.trans ((mul_le_mul_of_nonneg_left e npos.le).trans z.kurtosis)
  have v0:0≤v:=by dsimp [v];positivity
  have k:=u μ row ((measurable_pi_apply j).comp z.xm) four cent m0 l0 h ((n:ℝ)^2) sg t nh ms ls nD mj lj gx
  let mass:=fun N:ℕ=>(Measure.pi fun _:Fin N=>μ).real (rawFaceSet h sg t row ∆ affineFaceSet h sg t row)
  let ei:=fun (q:ℝ)=>h^4*q*(∫x,(row x^2-1)^2 ∂μ)
  change mass (m+l)≤4*(ei ((m:ℝ)+l))+2*C*(|t| *(ei ((m:ℝ)+l))+(m:ℝ)⁻¹+(l:ℝ)⁻¹) at k
  rw [mn,mnR] at k
  apply k.trans
  change 4*v+2*C*(|t| *v+(m:ℝ)⁻¹+(l:ℝ)⁻¹)≤_
  have tv:=mul_le_mul tT vb v0 tp
  have b:=nib.trans (mul_le_mul_of_nonneg_left z.positive (by norm_num))
  nlinarith only [vb,mul_le_mul_of_nonneg_left tv cp.le,mul_le_mul_of_nonneg_left b cp.le]
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.model_trial_crossing
