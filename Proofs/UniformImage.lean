import SpatialJacobian
open MeasureTheory Real Set Finset Filter
open scoped ContDiff Topology NNReal
noncomputable section
namespace SelfNormalized.ShapeInverse
variable {E S:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- A common C^r norm for image probabilities, uniform in the region,
density, fitted chart and shift center satisfying the primitive estimates.
No Jacobian derivative is assumed. The chart needs one extra derivative. -/
theorem uniform_image_probability (μ:Measure E)[μ.IsAddHaarMeasure](r k:ℕ)(rp:1≤r)(kd:Module.finrank ℝ E<k)
    (B C L:ℝ)(Bp:0≤B)(Cp:0≤C)(L1:1≤L):
    ∃K:ℝ,∀(D:Set E),MeasurableSet D → ∀(g:E→ℝ),ContDiff ℝ r g → (∀z,0≤g z) → Integrable g μ →
    ((∫z,g z ∂μ)≤1) → (∀z (i:ℕ),i≤r → ‖iteratedFDeriv ℝ i g z‖≤C*decay k z) →
    ∀(Φ:E×S→E),ContDiff ℝ (r+1:ℕ) Φ →
    (∀q (i:ℕ), 1 ≤ i → i ≤ r+1 → ‖iteratedFDeriv ℝ i Φ q‖≤L) →
    (∀s,InjOn (fun z=>Φ (z,s)) D) → (∀z s,(fderiv ℝ (fun x=>Φ (x,s)) z).det≠0) →
    ∀(T:S→E),LipschitzWith 1 T → (∀z s,‖(z-T s)-Φ (z,s)‖≤B) →
      let H:=fun s=>∫z in (fun x=>Φ (x,s)) '' D,g z ∂μ
      (∀s,0≤H s ∧ H s≤1) ∧ ContDiff ℝ r H ∧ ∀s (j:ℕ),j≤r → ‖iteratedFDeriv ℝ j H s‖≤K:=by
  have L0:0≤L:=le_trans zero_le_one L1
  obtain ⟨N,N0,jets⟩:=abs_jacobian (E:=E) (S:=S) (r:=r) L L L0 L0
  let cost:=fun j:ℕ=>∑i∈range (j+1),(j.choose i:ℝ)*N*((j-i).factorial:ℝ)*(C*L^(j-i)*(1+B)^k)
  refine ⟨(∑j∈range (r+1),cost j)*∫z,decay k z ∂μ,?_⟩
  intro D dm g gd gp ig prob gb Φ fd fb inj nz T tl dis
  let A:=fun q:E×S=>fderiv ℝ (fun x=>Φ (x,q.2)) q.1
  let J:=fun q:E×S=>|(A q).det|
  have jf:=spatial_jet (r:=r) Φ fd L fb
  have jc:ContDiff ℝ r J:=(abs_smooth_jet (fun q:E×S=>(A q).det) ((det_smooth r).comp jf.1) (fun q=>nz q.1 q.2)).1
  have ff:ContDiff ℝ r Φ:=fd.of_le (by exact_mod_cast Nat.le_succ r)
  let I:S→L[ℝ]E×S:=ContinuousLinearMap.inr ℝ E S
  have ip:‖I‖≤1:=I.opNorm_le_bound (by norm_num) (fun x=>by simp [I,Prod.norm_def])
  have power(i:ℕ)(ip:1 ≤ i):L≤L^i:=by simpa using pow_le_pow_right₀ L1 ip
  have fbound(z:E)(s:S)(i:ℕ)(ii:1 ≤ i)(ir:i≤r):‖iteratedFDeriv ℝ i (fun t=>Φ (z,t)) s‖≤L^i:=by
    have af:=affine_jet_norm ir Φ ff I ip (z,0) s
    simp only [I,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] at af
    exact af.trans ((fb _ i ii (ir.trans (Nat.le_succ r))).trans (power i ii))
  have jbound(z:E)(s:S)(i:ℕ)(ir:i≤r):‖iteratedFDeriv ℝ i (fun t=>J (z,t)) s‖≤N:=by
    have af:ContDiff ℝ r (fun t=>A (z,t)):=jf.1.comp (contDiff_const.prodMk contDiff_id)
    have b0:‖A (z,s)‖≤L:=by simpa only [norm_iteratedFDeriv_zero] using jf.2 z s 0 (Nat.zero_le r)
    exact (jets (fun t=>A (z,t)) af (fun t=>nz z t)).2 s b0
       (fun j ji jr=>(jf.2 z s j jr).trans (power j ji)) i ir
  exact all_order_image rp μ D dm kd g gd gp ig prob Φ ff J jc inj (fun _ _=>rfl) T tl B C L N Bp Cp L0 N0 dis gb fbound jbound
end SelfNormalized.ShapeInverse
