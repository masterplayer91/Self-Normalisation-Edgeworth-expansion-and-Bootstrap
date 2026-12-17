import SignedRows
open MeasureTheory Real Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.PhysicalTail
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CutProjection SelfNormalized.ScalarMarked SelfNormalized.EndpointVariance SelfNormalized.FaceDeletion SelfNormalized.PopulationAssembly

/-- The exact population-to-hard-clipped retained rectangle estimate, including both
signs and every endpoint convention, from the stated row model and retained Gaussian
face-weight budget. No scalar probability or analytic assumptions remain as inputs. -/
theorem retained_population_deletion {q M H bC ρ₀ ρ J:ℝ} (hq:3≤q) (hm:0≤M) (H0:0≤H) (b0:0<bC)
    (r0:0≤ρ₀) (rsep:ρ₀<ρ) (r1:ρ<1) (J0:0≤J) (s:ℕ) (hs:2≤s) :
    ∃C:ℝ, 0≤C ∧ ∀ᶠ D:ℝ in atTop,∀ {p m:ℕ} (P:RowLaw p) (sym:Bool),
    0<p → momentBound P q M → standardRows P → projectedGap P 1 bC ρ₀ →
    (sym=true → q≤4 ∧ ∀i j l,(∫ x:Vec p,x i*x j*x l ∂(P:Measure _))=0) →
    tailScale (m+1) p q≤exp (1-D) → (sym=false → (wScale (m+1) p)^s≤exp (1-D)) →
    ∀ {ι:Type} [Fintype ι] (I:Fin p→Set ℝ) (E:ι→Set ℝ) (j:ι→Fin p) (sg:ι→Bool) (t:ι→ℝ),
    (∀i,0≤t i ∧ t i≤H*sqrt (ell p+D)) → (∀i,MeasurableSet (E i)) →
    (∀v:Vec p,v∈box I ↔ ∀i,signed (sg i) (v (j i))∈E i) →
    (∀i,∀y<t i,∀z<t i,y∈E i ↔ z∈E i) → (∑ i,Deletion.gaussianTail (t i))≤J*D →
    let τ:=(D*paperX (m+1) p)⁻¹
    |rectangleMass P (m+1) (box I)-(rowArray (m+1) P).real {x|modifiedStatistic τ CapFourier.root0 x∈box I}| ≤ C*(tailScale (m+1) p q*D^(q+1)) := by
  let K:=tailConstant bC ρ
  have rr:0≤ρ:=r0.trans rsep.le
  have pos:0<1-ρ^2:=by nlinarith [mul_pos (sub_pos.mpr r1) (show 0<1+ρ by linarith)]
  have pos2:0<1-exp (-1):=by linarith [exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0)]
  have kp:0≤K:=by unfold K tailConstant windowConstant;positivity
  let B:=max centralFactor (2*K)
  let C0:=max centralFactor (4*exp 1*B)
  have bp:0≤B:=le_trans (by positivity) (le_max_right ..)
  have cp:0≤C0:=le_trans (by positivity) (le_max_right ..)
  refine ⟨C0*M*J,by positivity,?_⟩
  have decay:= (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q 1 zero_lt_one).const_mul (M*(2*exp 1)*exp 1)
  rw [mul_zero] at decay
  have Q:0<q:=by linarith
  filter_upwards [clipped_band hq hm H0 b0 r0 rsep r1 s hs,manuscript_cutoff_growth Q,decay.eventually_lt_const
    (by norm_num : (0:ℝ)<1/2),eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*H^2)] with D band cut dec D1 dom
  intro p m P sym hp mo st gap third tail cubic ι _ I E j sg t th meas rep stable faces τ
  let N:ℝ:=m+1
  have np:0<N:=by dsimp [N];positivity
  have L1:1≤ell p:=by unfold ell;linarith [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  have xp:0<paperX (m+1) p:=div_pos (sqrt_pos.mpr (by linarith)) (sqrt_pos.mpr (by positivity))
  have Dp:0<D:=by linarith
  have tp:0<τ:=inv_pos.mpr (mul_pos Dp xp)
  have id := population_tail_identity (n:=m+1) (by omega) hp q
  have xp1: D*paperX (m+1) p≤1 := by
    have big:=cut (m+1:ℕ) (paperX (m+1) p) (by exact_mod_cast Nat.succ_pos m) xp (id.trans_le tail)
    have le:1≤exp (D/(2*q)):=one_le_exp (by positivity)
    exact (one_le_inv₀ (mul_pos Dp xp)).mp (le.trans big)
  have nn : ((m+1:ℕ):ℝ)*(M/τ^q)=M*D^q*tailScale (m+1) p q := by
    rw [←id];dsimp only [τ];rw [inv_rpow (mul_nonneg Dp.le xp.le),div_inv_eq_mul,mul_rpow Dp.le xp.le];ring
  have mark:((m+1:ℕ):ℝ)*(M/τ^q)*(2*exp 1)≤1/2 := by
    rw [nn]
    have comp:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tail (mul_nonneg hm (rpow_nonneg Dp.le q))) (by positivity : 0≤2*exp 1)
    apply comp.trans;apply le_of_lt
    convert dec using 1;rw [show 1-D=1+-D by ring,exp_add];ring
  have tmax (i:ι) : (t i)^2 ≤ ((m+1:ℕ):ℝ) := by
    have sg0:=scalar_geometry (n:=((m+1:ℕ):ℝ)) (m:=((m+1:ℕ):ℝ)) (L:=ell p) (by positivity) (by positivity)
      (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m]) L1 D1 H0 dom (th i).1 (th i).2
    let h:=(sqrt ((m+1:ℕ):ℝ))⁻¹
    have geom: τ*h*|t i|≤1:=sg0.1
    have norm: h*t i≤D*paperX (m+1) p:=by rw [abs_of_nonneg (th i).1, mul_assoc,←div_eq_inv_mul,div_le_one (mul_pos Dp xp)] at geom;exact geom
    have arr:h*t i≤1:=norm.trans xp1
    have it:t i≤sqrt ((m+1:ℕ):ℝ) := by
      dsimp [h] at arr;rw [←div_eq_inv_mul,div_le_one (sqrt_pos.mpr (by positivity))] at arr;exact arr
    exact (pow_le_pow_left₀ (th i).1 it 2).trans_eq (sq_sqrt (by positivity))
  have far (i:ι):N/2+(t i)^2/2≤(m+1:ℕ) := by have z:=tmax i;dsimp only [N];push_cast at *;linarith
  have loc (i:ι) (k:ℕ) (kn:k≤m+1) (z:ℝ) (zz:2≤z) (zh:z≤H*sqrt (ell p+D)) (bar:N/2+z^2/2≤k) :
      upper ((P:Measure (Vec p)).map (col (j i) (sg i))) k (truncate τ) z ≤ K*Deletion.gaussianTail z := by
    have half:m+1≤2*k := by
      have sq:=sq_nonneg z;dsimp only [N] at bar
      exact_mod_cast (show (m:ℝ)+1≤2*k by linarith)
    rw [signed_marginal]
    cases b:sg i
    · exact band P (j i) z sym (by omega) hp half kn zz zh mo st gap third tail cubic
    · obtain ⟨mo',st',gap',third'⟩:=reflected_assumptions P mo st gap sym third
      exact band (reflected P) (j i) z sym (by omega) hp half kn zz zh mo' st' gap' third' tail cubic
  have total:=retained_from_clipped P I E j sg t tp (by linarith) hm bp kp (le_max_left ..) (le_max_right ..)
    (by positivity : 0≤N/2) far th mo meas rep stable mark loc faces
  apply total.trans_eq;rw [nn,rpow_add Dp,rpow_one];dsimp only [C0];ring
end SelfNormalized.PhysicalTail
end
