import SelfNormalized.Section818ScatterMGDef
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n:ℕ} {ν:ProbabilityMeasure ℝ} {A B D L σ t r:ℝ}

theorem add_prices (an:0≤A) (bn:0≤B) (ln:0≤L) (dp:1≤D) (sp:0<σ)
    {x y z:ℝ} (yn:0≤y) (zn:0≤z) (center:|x-1|≤A/D)
    (cube:y≤A/(√D)^3) (cross:√D*y≤√A*σ)
    (fourth:D^2*z≤A^2) (price:(x-1)^2+D*z≤σ^2)
    (ts:|t|≤L*√D) (rs:|r|≤L*(D+1/σ)):
    let R:=capSize A L
    t^2/2*x+r*(x-1)+linearFee B R*(|t|^3*y)+
      crossFee B R*(|t| *|r| *y)+squareFee B R*(r^2*z)≤ t^2/2+cost A B L:=by
  intro R
  have dd:=zero_lt_one.trans_le dp
  have sd:=sqrt_pos.mpr dd
  have zσ:z≤σ^2:=(le_mul_of_one_le_left zn dp).trans
    ((le_add_of_nonneg_left (sq_nonneg _)).trans price)
  have xσ:|x-1| ≤σ:=by
    apply le_of_sq_le_sq _ sp.le
    rw [sq_abs]
    exact (le_add_of_nonneg_right (mul_nonneg dd.le zn)).trans price
  have τ:=pow_le_pow_left₀ (abs_nonneg _) ts 2
  rw [sq_abs,mul_pow,sq_sqrt dd.le] at τ
  have a:t^2/2*x≤t^2/2+L^2*A/2:=by
    have m:=(mul_le_mul τ center (abs_nonneg _) (by positivity)).trans_eq
      (show L^2*D*(A/D)=L^2*A by field_simp;ring)
    linarith only [m,mul_le_mul_of_nonneg_left (le_abs_self (x-1)) (sq_nonneg t)]
  have e:r*(x-1)≤L*(A+1):=by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right rs (abs_nonneg _)).trans
    rw [mul_assoc,add_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) ln
    · rw [mul_comm];exact (le_div_iff₀ dd).mp center
    · rw [one_div,inv_mul_eq_div];exact (div_le_one sp).mpr xσ
  have f:|t|^3*y≤L^3*A:=by
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ts 3) cube yn (by positivity)).trans_eq ?_
    rw [mul_pow]
    field_simp;ring
  have g:|t| *|r| *y ≤ L^2*(A+√A):=by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul ts rs (abs_nonneg _) (by positivity)) yn).trans
    have p:(√D)^3*y≤A:=(mul_comm ..).le.trans ((le_div_iff₀ (by positivity)).mp cube)
    have h:√D*y/σ ≤ √A:=(div_le_iff₀ sp).mpr cross
    have eq:L*√D*(L*(D+1/σ))*y=L^2*((√D)^3*y+√D*y/σ):=by
      rw [show (√D)^3=D*√D by rw [pow_succ,sq_sqrt dd.le]]
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left (add_le_add p h) (sq_nonneg _)
  have h:r^2*z≤2*L^2*(A^2+1):=by
    have q:=pow_le_pow_left₀ (abs_nonneg _) rs 2
    rw [sq_abs,mul_pow] at q
    have u:(D+1/σ)^2*z≤2*(A^2+1):=by
      have v:(1/σ)^2*z≤1:=by
        rw [div_pow,one_pow,one_div,inv_mul_eq_div]
        exact (div_le_one (by positivity)).mpr zσ
      linarith only [fourth,v,mul_nonneg (sq_nonneg (D-1/σ)) zn]
    refine (mul_le_mul_of_nonneg_right q zn).trans ?_
    rw [mul_assoc];exact (mul_le_mul_of_nonneg_left u (sq_nonneg L)).trans_eq (by ring)
  have l₁:=mul_le_mul_of_nonneg_left f (show 0≤linearFee B R by unfold linearFee;positivity)
  have l₂:=mul_le_mul_of_nonneg_left g (show 0≤crossFee B R by unfold crossFee;positivity)
  have l₃:=mul_le_mul_of_nonneg_left h (show 0≤squareFee B R by unfold squareFee;positivity)
  exact (add_le_add (add_le_add (add_le_add (add_le_add a e) l₁) l₂) l₃).trans_eq
    (by unfold cost;dsimp only;unfold R;ring)

end OrdinaryWildThreeHalves.EvenFit.Scatter
