import ProjectedIid
import Scales

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
set_option maxHeartbeats 900000
namespace SelfNormalized.ProjectionDisk

/-- Uniform calibration of all three nonlinear disk costs. The physical and
analytic disks use radii D^(1/4) and D^(1/8), respectively. Threshold/tilt
dependence enters only through the common bounded curvature envelope C. -/
theorem calibrated_capped_cost (P A C B:ℝ) (P0:0≤P) (A0:0≤A) (C1:1≤C) (B0:8*(P+3)≤B) :
    ∀ᶠ D:ℝ in atTop, ∀ (k m:ℕ) (Rv Rstar Λu g gb:ℝ), (k:ℝ)≤A*D →
      RowCoefficient.physicalCap B D≤m → Rv=D^(1/8:ℝ) → Rv≤Rstar → D^(5/4:ℝ)≤Λu →
      0≤g → g≤C → 0≤gb → gb≤C →
      let e1 := (Rstar⁻¹)^(m+1)/(1-Rstar⁻¹)
      let e2 := 2*(Rv⁻¹)^(m+1)/(1-Rv⁻¹)
      2*g*e1 + 4*k*(gb+2*g)*Real.exp (-Λu/2) + 2*g*e2 ≤ Real.exp (-P*D) := by
  filter_upwards [eventually_ge_atTop (max (max 2 (Real.log 4)) (4*C+12*C*A)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop (2*(P+2))] with D hD rv2 du
  intro k m Rv Rstar Λu g gb kbd mcap he rv leΛ g0 gc gb0 gbc e1 e2
  have D2:2≤D:=(le_max_left _ _).trans ((le_max_left _ _).trans hD)
  have D0:0<D:=by linarith
  have Dc:4*C+12*C*A≤D:=(le_max_right _ _).trans hD
  have Dg:Real.log 4≤D:=(le_max_right _ _).trans ((le_max_left _ _).trans hD)
  have ld:0<Real.log D:=Real.log_pos (by linarith)
  have nb:B*D/Real.log D≤(m:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast mcap)
  have deg:8*((P+2)*D+Real.log 4)/Real.log D≤(m:ℝ)+1 := by
    refine (div_le_div_of_nonneg_right ?_ ld.le).trans (nb.trans (by linarith))
    nlinarith [mul_le_mul_of_nonneg_right B0 D0.le]
  have e2b:e2≤Real.exp (-(P+2)*D) := by
    simpa only [e2,he] using calibrated_jet_degree D (P+2) (by linarith) (by linarith) m rv2 deg
  have v2:2≤Rv:=he▸rv2
  have r2:2≤Rstar:=v2.trans rv
  have ir:0≤Rstar⁻¹:=by positivity
  have iv:0≤Rv⁻¹:=by positivity
  have ii:Rstar⁻¹≤Rv⁻¹:=inv_anti₀ (by linarith) rv
  have iv1:Rv⁻¹<1:=(inv_lt_one₀ (by linarith)).mpr (by linarith)
  have ir1:Rstar⁻¹<1:=ii.trans_lt iv1
  have e1b:e1≤Real.exp (-(P+2)*D) := by
    apply le_trans _ e2b
    unfold e1 e2
    apply div_le_div₀ (by positivity) _ (by linarith) (by linarith)
    exact (pow_le_pow_left₀ ir ii _).trans (by nlinarith [pow_nonneg iv (m+1)])
  have pow:D^(5/4:ℝ)=D*D^(1/4:ℝ) := by
    rw [show (5/4:ℝ)=1+(1/4:ℝ) by norm_num,Real.rpow_add D0,Real.rpow_one]
  have eb:Real.exp (-Λu/2) ≤ Real.exp (-(P+2)*D) := by
    apply Real.exp_le_exp.mpr
    rw [pow] at leΛ
    nlinarith [mul_le_mul_of_nonneg_left du D0.le]
  let W:=Real.exp (-(P+2)*D)
  have w0:0≤W:=(Real.exp_pos _).le
  have C0:0≤C:=by linarith
  have mid:4*(k:ℝ)*(gb+2*g)*Real.exp (-Λu/2)≤(12*C*A*D)*W := by
    apply mul_le_mul _ eb (Real.exp_pos _).le (by positivity)
    have x:=mul_le_mul kbd (show gb+2*g≤3*C by linarith) (by positivity) (by positivity)
    linarith [x]
  have z : 2*g*e1≤2*C*W := mul_le_mul (by linarith) e1b (div_nonneg (pow_nonneg ir _) (by linarith)) (by positivity)
  have v : 2*g*e2≤2*C*W := mul_le_mul (by linarith) e2b (div_nonneg (by positivity) (by linarith)) (by positivity)
  have cc:4*C+12*C*A*D≤Real.exp (2*D) := by
    have dz:D≤Real.exp D:=by linarith [Real.add_one_le_exp D]
    have t:4*C+12*C*A*D≤D^2:=by nlinarith only [mul_le_mul_of_nonneg_right Dc D0.le,mul_nonneg C0 (by linarith only [D2] :0≤D-1)]
    rw [show 2*D=D+D by ring,Real.exp_add]
    exact t.trans (by simpa only [pow_two] using mul_le_mul dz dz D0.le (Real.exp_pos _).le)
  calc
    _ ≤ (4*C+12*C*A*D)*W := by linarith only [mid,z,v]
    _ ≤ _ := mul_le_mul_of_nonneg_right cc w0
    _ = _ :=by unfold W;rw [←Real.exp_add];congr 1;ring
end SelfNormalized.ProjectionDisk
