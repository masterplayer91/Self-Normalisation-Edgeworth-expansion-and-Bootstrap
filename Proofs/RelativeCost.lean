import UniformProjection
import NoisePayment

noncomputable section
namespace SelfNormalized.CutProjection
open Real Filter
open scoped Topology BigOperators
open SelfNormalized.ProjectedSandwich

set_option maxHeartbeats 750000 in
/-- Bandwidth choice and all numeric absorption in retained_projection. The dimension base
depends on the class, independently of requested precision P and level/degree constant A. -/
theorem paid_relative_cost {κ K c:ℝ} (hκ:0<κ) (hK:0<K) (hc:0<c) :
    ∃ Z:ℝ,1≤Z ∧ ∀{A T P:ℝ},1≤A→1≤T→0<P→
      ∃ N:ℝ, ∀ᶠ D:ℝ in atTop, ∀ (k n m:ℕ) {h:ℝ},
      N≤n → 0<k → 0≤h → (k:ℝ)≤A*D → (m:ℝ)≤A*D → D≤A*log n →
      (h+1)^2≤A*sqrt n → D^2≤n →
      let σ:=exp (-(c*n/(8*(k:ℝ))))
      let w:=exp (-(c*n/(16*(k:ℝ))))
      projectedRelativeCost k n m κ K h w σ c D (exp (-(P+4)*D)) T≤Z^k*exp (-P*D) := by
  let B:=max 1 capCost
  have b1:1≤B:=le_max_left _ _
  obtain ⟨F,f1,freq⟩:=uniform_frequency_cost hc b1
  let v:=sqrt (π/(K⁻¹/2))
  let Y:=2*exp (K/2)*exp (1+κ⁻¹/2)*v
  let Y':=max 1 Y
  let Z:=3*exp 1*(F*Y')
  have Y1:1≤Y':=le_max_left _ _
  have Y0:0≤Y:=by dsimp [Y,v];positivity
  have fy:1≤F*Y':=one_le_mul_of_one_le_of_one_le f1 Y1
  have ec:1≤exp (1:ℝ):=one_le_exp zero_le_one
  have t3:1≤3*exp (1:ℝ):=by linarith
  have z1:1≤Z:=one_le_mul_of_one_le_of_one_le t3 fy
  refine ⟨Z,z1,?_⟩
  intro A T P a1 t1 pp
  let C:=T+2
  have C1:1≤C:=by dsimp [C];linarith
  let A':=A*A
  have a':1≤A':=one_le_mul_of_one_le_of_one_le a1 a1
  have aa:A≤A':=le_mul_of_one_le_right (zero_le_one.trans a1) a1
  have pn':=paid_strip_parameters a' t1 hκ hK hc pp
  obtain ⟨N₀,pay⟩:=eventually_atTop.1 pn'
  refine ⟨max N₀ (exp 1),?_⟩
  filter_upwards [freq C1 a1 pp,eventually_ge_atTop (1:ℝ)] with D df d1
  intro k n m h ns k0 h0 kb mb logD hb dn σ w
  have n1:1≤(n:ℝ):=ec.trans ((le_max_right _ _).trans ns)
  have l1:1≤log (n:ℝ):=by simpa using log_le_log (exp_pos 1) ((le_max_right _ _).trans ns)
  have kp:0<(k:ℝ):=by exact_mod_cast k0
  have dp:0<D:=by linarith
  have hn:0≤(n:ℝ):=by positivity
  have a0:0≤A:=zero_le_one.trans a1
  let a:=c*(n:ℝ)/(32*(k:ℝ))
  have ap:0≤a:=by dsimp [a];positivity
  have klog:(k:ℝ)≤A'*log n:=kb.trans (by dsimp [A']; rw [mul_assoc];exact mul_le_mul_of_nonneg_left logD a0)
  have mlog:(m:ℝ)≤A'*log n:=mb.trans (by dsimp [A'];rw [mul_assoc];exact mul_le_mul_of_nonneg_left logD a0)
  have lg:=logD.trans (mul_le_mul_of_nonneg_right aa (by linarith only [l1]))
  have hs:=hb.trans (mul_le_mul_of_nonneg_right aa (sqrt_nonneg _))
  obtain ⟨L,H₀,L0,normG,lf,paid,rad⟩:=pay n ((le_max_left _ _).trans ns) k m k0 h0 d1 klog mlog lg hs
  have se:σ=exp (-4*a):=by dsimp [σ,a];congr 1;field_simp;ring
  have we:w=exp (-2*a):=by dsimp [w,a];congr 1;field_simp;ring
  have wr:w≤1:=by rw [we];apply exp_le_one_iff.mpr;linarith
  have wp:0≤w:=by dsimp [w];positivity
  let H:=max T (2*capCost^k)
  let J:=((m+1:ℕ):ℝ)*T
  let ε:=exp (-(P+4)*D)
  let W:=frequencyCost k (max m k) σ c D n ((H+1)*ε) (H+J) H
  have cc:0≤capCost:=by unfold capCost; positivity
  have H0:0≤H:=zero_le_one.trans (t1.trans (le_max_left _ _))
  have bpow:1≤B^k:=one_le_pow₀ b1
  have HH:H≤C*B^k:=by
    apply max_le
    · apply (le_mul_of_one_le_right (by linarith : 0≤T) bpow).trans
      exact mul_le_mul_of_nonneg_right (by dsimp [C];linarith) (zero_le_one.trans bpow)
    · apply mul_le_mul (by dsimp [C];linarith) (pow_le_pow_left₀ cc (le_max_right _ _) k) (pow_nonneg cc k) (by linarith only [C1])
  have jc:J≤C*((max m k:ℕ)+1:ℝ):=by
    dsimp [J];push_cast;rw [mul_comm C]
    exact mul_le_mul (add_le_add_right (le_max_left _ _) _) (show T≤C by dsimp [C];linarith) (zero_le_one.trans t1) (by positivity)
  have mx:((max m k:ℕ):ℝ)≤A*D:=by exact_mod_cast (show max (m:ℝ) (k:ℝ)≤A*D from max_le mb kb)
  have wb:W≤F^k*exp (-P*D):=df k0 kb mx dn H0 HH (by dsimp [J];positivity) jc (exp_pos _).le le_rfl
  let rad':=2*((κ⁻¹/κ)*((k:ℝ)*(h+w)^2)+(k:ℝ))
  have rr:rad'≤a:=by
    apply le_trans _ rad
    dsimp only [rad'];gcongr
  have sp:0<σ:=by dsimp [σ];positivity
  have powe:σ^2*rad'/2≤1:=by
    have expo:σ^2=exp (-8*a):=by rw [se,←exp_nat_mul];congr 1;norm_num;ring
    have ka:a≤exp (8*a):=by linarith only [add_one_le_exp (8*a),ap]
    have h₁: exp (-8*a)*a≤1:=by
      rw [show -8*a=-(8*a) by ring,exp_neg,←div_eq_inv_mul,div_le_one (exp_pos _)];exact ka
    have h₂:=mul_le_mul_of_nonneg_left rr (exp_pos (-8*a)).le
    rw [expo];linarith
  let E:=W*exp (σ^2*rad'/2)*Y^k
  have w0:0≤W:=by dsimp [W,frequencyCost,degreeCost,ε,H,J];positivity
  have e0:0≤E:=by dsimp only [E];positivity
  have ecost:E≤ (F*Y')^k*exp 1*exp (-P*D):=by
    dsimp only [E]
    calc _≤ (F^k*exp (-P*D))*exp 1*Y'^k:=by
               apply mul_le_mul _ (pow_le_pow_left₀ Y0 (le_max_right _ _) k) (pow_nonneg Y0 _) (by positivity)
               exact mul_le_mul wb (exp_le_exp.mpr powe) (exp_pos _).le (by positivity)
         _=_:=by rw [mul_pow F];ring
  let floor:=exp (-(κ⁻¹*((k:ℝ)*(h+1)^2))/2)/v^k
  let Nrm:=sqrt ((m.factorial:ℝ)*T^2)
  have last:=relative_noise_paid k ap L0 (mul_nonneg pp.le dp.le) (F:=floor) (N:=Nrm) lf normG e0 paid
  change  _ ≤ _
  have rr':projectedRelativeCost k n m κ K h w σ c D ε T≤2*E+exp (-(P*D)):=by
    unfold projectedRelativeCost
    change E + (E*(_)+_+Nrm*(_+_))/floor ≤ _
    simpa only [←se,←we] using last
  apply rr'.trans
  have ee:0≤exp (-P*D):=(exp_pos _).le
  have absC:exp 1≤(F*Y')^k*exp 1:=le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ fy)
  have zz:(3*exp 1)*(F*Y')^k≤Z^k:=by
    change _ ≤ (3*exp 1*(F*Y'))^k
    rw [mul_pow (3*exp 1)];apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans fy) _)
    simpa using pow_le_pow_right₀ t3 k0
  rw [show -(P*D)=-P*D by ring]
  nlinarith only [ecost,mul_le_mul_of_nonneg_right zz ee,mul_le_mul_of_nonneg_right (ec.trans absC) ee]

end SelfNormalized.CutProjection
