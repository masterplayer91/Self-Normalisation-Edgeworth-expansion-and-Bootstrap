import BandAbsorb

noncomputable section
namespace SelfNormalized.ProjectedSandwich
open Real Filter
open scoped Topology BigOperators

private theorem pow_absorb {η B A:ℝ} (ηp:0<η) (hb:1≤B) (ha:1≤A) :
    ∀ᶠ D:ℝ in atTop, ∀m:ℕ, (m:ℝ)≤A*D → B^m≤exp (η*D^2) := by
  filter_upwards [factorial_budget ha hb ηp] with D f
  intro m mm
  apply le_trans _ (f m mm)
  exact le_mul_of_one_le_right (by positivity) (show 1≤(m.factorial:ℝ) by exact_mod_cast Nat.factorial_pos m)

private theorem linear_absorb {η T:ℝ} (hη:0<η) :
    ∀ᶠ D:ℝ in atTop, T*D≤η*D^2 := by
  filter_upwards [eventually_ge_atTop (T/η),eventually_ge_atTop (0:ℝ)] with D h d
  have hh: T≤D*η :=(div_le_iff₀ hη).mp h
  nlinarith only [mul_le_mul_of_nonneg_right hh d]

/-- Quantitative frequency-band integration. The dimensional base F depends only on the
characteristic-function/Gaussian damping c and the single-coordinate multiplier base B;
A, C and the requested precision P affect only the eventual cutoff D. -/
theorem uniform_frequency_cost {c B:ℝ} (cp:0<c) (bp:1≤B) :
    ∃ F:ℝ,1≤F ∧ ∀{C A P:ℝ},1≤C→1≤A→0<P→∀ᶠ D:ℝ in atTop,
    ∀{k m:ℕ} {n H Q ε:ℝ},0<k→(k:ℝ)≤A*D→(m:ℝ)≤A*D→ D^2≤n →
      0≤H → H≤C*B^k → 0≤Q → Q≤C*((m:ℝ)+1) → 0≤ε → ε≤exp (-(P+4)*D) →
      frequencyCost k m (exp (-(c*n/(8*(k:ℝ))))) c D n ((H+1)*ε) (H+Q) H ≤
        F^k * exp (-P*D) := by
  let b₁:=(sqrt (2*π))⁻¹^2*sqrt (π/(c/4))
  let b₂:=4*(sqrt (2*π))⁻¹*((sqrt (2*π))⁻¹*sqrt (π/(1/4)))
  let B₁:=max 1 b₁
  let B₂:=max 1 b₂
  let B₃:=max 1 (2/c)
  let F:= B*B₁
  have f1:1≤F:=one_le_mul_of_one_le_of_one_le bp (le_max_left _ _)
  have b0:0≤B:=by linarith
  have p1:0≤b₁:=by dsimp [b₁];positivity
  have p2:0≤b₂:=by dsimp [b₂];positivity
  refine ⟨F,f1,?_⟩
  intro C A P hC hA pp
  let η:=c/32
  have ηp:0<η:=by dsimp [η];positivity
  have fkt:=factorial_budget hA (le_max_left 1 b₂) ηp
  have fmd:=factorial_budget hA (le_max_left 1 (2/c)) ηp
  filter_upwards [fkt,fmd,pow_absorb ηp bp hA,
    linear_absorb (T:=P+4) ηp,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (C+1),eventually_ge_atTop (C*A+2*C+1),
    eventually_ge_atTop (2+c),eventually_ge_atTop ((1+c/2)/η),
    Real.isLittleO_log_id_atTop.bound (show 0<(1/2:ℝ) by norm_num),
    eventually_ge_atTop (2/η)] with D fk fm fh la hd hdc hda hcc hηd lg large
  intro k m n H Q ε kp kd md dn hp hc qp qc ep ec
  have Dp:0<D:=by linarith
  have ηd:1≤η*D^2:=by
    have t:2≤D*η:=(div_le_iff₀ ηp).mp large
    nlinarith only [mul_le_mul_of_nonneg_right t Dp.le,hd]
  have Bk:1≤B^k:=one_le_pow₀ bp
  have B1k:b₁^k≤B₁^k:=pow_le_pow_left₀ p1 (le_max_right _ _) k
  have Fk:1≤F^k:=one_le_pow₀ f1
  have ed:0≤exp (-(P+4)*D):= (exp_pos _).le
  have H1:H+1≤(C+1)*B^k:=by nlinarith only [hc,Bk]
  have C₁:C+1≤exp D:= hdc.trans ((by linarith [add_one_le_exp D]) : D≤exp D)
  have small:((H+1)*ε)*b₁^k≤F^k*exp (-(P+3)*D) := by
    calc _ ≤ ((exp D*B^k)*exp (-(P+4)*D))*B₁^k := by
               apply mul_le_mul _ B1k (pow_nonneg p1 _) (by positivity)
               exact mul_le_mul (H1.trans (mul_le_mul_of_nonneg_right C₁ (zero_le_one.trans Bk))) ec ep (by positivity)
         _ = F^k*exp (-(P+3)*D) := by dsimp [F];rw [mul_pow,show -(P+3)*D=D+(-(P+4)*D) by ring,exp_add];ring
  have fD : D≤η*D^2 := by
    have t:2≤D*η:=(div_le_iff₀ ηp).mp large
    nlinarith only [mul_le_mul_of_nonneg_right t Dp.le,hd]
  have U1 : H+Q≤exp (3*(η*D^2)) := by
    have qA:((m:ℝ)+1)≤(A+1)*D:=by linarith
    have qB:C*((m:ℝ)+1)≤(C*(A+1))*D:=by rw [mul_assoc];gcongr
    have dpow:D^2≤ exp (2*D):=by rw [show 2*D=D+D by ring,exp_add,pow_two];gcongr <;> linarith [add_one_le_exp D]
    have ca:C*(A+1)≤D:=by nlinarith only [hda,hC]
    have qq:Q≤exp (2*(η*D^2)):=qc.trans (qB.trans ((mul_le_mul_of_nonneg_right ca Dp.le).trans (by rw [←sq];exact dpow.trans (exp_le_exp.mpr (by linarith)))))
    have CC:C≤exp (η*D^2):=(by linarith : C≤C+1).trans (C₁.trans (exp_le_exp.mpr fD))
    have hh:H≤exp (2*(η*D^2)):=by
      apply hc.trans;rw [two_mul,exp_add];exact mul_le_mul CC (fh k kd) (zero_le_one.trans Bk) (exp_pos _).le
    have e2:2≤exp (η*D^2):=by linarith [add_one_le_exp (η*D^2)]
    rw [show 3*(η*D^2)=2*(η*D^2)+η*D^2 by ring,exp_add]
    nlinarith only [hh,qq,mul_le_mul_of_nonneg_left e2 (exp_pos (2*(η*D^2))).le]
  have smc:c/2≤η*D^2:=by
    have ce:1+c/2≤D*η:=(div_le_iff₀ ηp).mp hηd
    nlinarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg Dp.le ηp.le),ce]
  have dcost:degreeCost c m≤exp (2*(η*D^2)):=by
    unfold degreeCost;rw [two_mul,exp_add]
    apply mul_le_mul _ (exp_le_exp.mpr smc) (exp_pos _).le (exp_pos _).le
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_right _ _) m) (by positivity)).trans (fm m md)
  have mixed:(H+Q)*degreeCost c m*exp (-(c/4)*D^2)≤exp (-(P+3)*D):=by
    have e : 3*(η*D^2)+2*(η*D^2)+(-(c/4)*D^2)≤-(P+3)*D:=by dsimp [η] at la ⊢;nlinarith only [la,cp,hd,sq_nonneg D]
    calc _ ≤ exp (3*(η*D^2))*exp (2*(η*D^2))*exp (-(c/4)*D^2) := by
              apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
              apply mul_le_mul U1 dcost _ (exp_pos _).le;unfold degreeCost;positivity
         _ ≤ _ := by rw [←exp_add,←exp_add];exact exp_le_exp.mpr e
  have fcomp:b₁^k≤F^k:=B1k.trans (pow_le_pow_left₀ (le_max_left 1 b₁ |>.trans' zero_le_one) (le_mul_of_one_le_left (by positivity) bp) k)
  have plateau:b₂^k*H*(k.factorial:ℝ)*exp (1/4)*exp (-(5*c*n/8))≤ exp (-(P+3)*D) := by
    have fe : b₂^k*(k.factorial:ℝ)≤exp (η*D^2):=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p2 (le_max_right _ _) k) (by positivity)).trans (fk k kd)
    have hcost:H≤exp (3*(η*D^2)):=le_trans (by linarith) U1
    calc _ ≤ exp (η*D^2)*exp (3*(η*D^2))*exp (η*D^2)*exp (-(5*c*n/8)) := by
              rw [show b₂^k*H*(k.factorial:ℝ)=b₂^k*(k.factorial:ℝ)*H by ring]; gcongr <;> linarith
         _ ≤ _ := by rw [←exp_add,←exp_add,←exp_add];apply exp_le_exp.mpr;dsimp [η] at la ⊢;nlinarith only [la,hd,mul_le_mul_of_nonneg_left dn cp.le,cp,sq_nonneg D]
  rw [exact_frequency_cost k m kp,add_mul]
  change (H+1)*ε*b₁^k+(H+Q)*degreeCost c m*exp (-(c/4)*D^2)*b₁^k+_≤_
  change (H+1)*ε*b₁^k+(H+Q)*degreeCost c m*exp (-(c/4)*D^2)*b₁^k+ b₂^k*H*k.factorial*exp (1/4)*exp (-(5*c*n/8)) ≤ F^k*exp (-P*D)
  have ix:=mul_le_mul mixed fcomp (pow_nonneg p1 k) (exp_pos _).le
  have mult: exp (-(P+3)*D) ≤F^k*exp (-(P+3)*D):=le_mul_of_one_le_left (exp_pos _).le Fk
  have ff:3≤exp (3*D):=by linarith [add_one_le_exp (3*D)]
  rw [show -P*D=-(P+3)*D+3*D by ring,exp_add]
  nlinarith only [small,ix,plateau.trans mult,mul_le_mul_of_nonneg_left ff (mul_nonneg (zero_le_one.trans Fk) (exp_pos (-(P+3)*D)).le)]

end SelfNormalized.ProjectedSandwich
