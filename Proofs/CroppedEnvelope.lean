import ProjectedEnvelope
import LocalizedRectangles
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments OperatorCylinder MeasureTheory Real Finset
open RareGaussian CutProjection PopulationAssembly ExitSectors Filter Set GrowingGaussian
open scoped BigOperators Matrix

theorem faceHeight {p:ℕ} (hp:0<p){D:ℝ}(dd:1≤D):1+truncationHeight p D≤9*D*sqrt (ell p):=by
  have L:1≤ell p:=by unfold ell;linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have l:1≤sqrt (ell p):=by simpa only [sqrt_one] using sqrt_le_sqrt L
  let w:=D*sqrt (ell p)
  have a:sqrt (ell p)≤w:=le_mul_of_one_le_left (sqrt_nonneg _) dd
  have b:D≤w:=le_mul_of_one_le_right (by linarith) l
  have x:1≤w:=dd.trans b
  have sqle:=pow_le_pow_left₀ (sqrt_nonneg (ell p)) a 2
  rw [sq_sqrt (by linarith)] at sqle
  have sq:ell p+D≤(2*w)^2:=by nlinarith [mul_nonneg (show 0≤w by linarith) (sub_nonneg.mpr x),sq_nonneg w]
  have sr:=sqrt_le_sqrt sq
  rw [sqrt_sq (by linarith)] at sr
  dsimp only [w] at sr x
  dsimp [truncationHeight];linarith

theorem cropped_joint_envelope (s:ℕ)(ss:2≤s){q M κ K:ℝ}
    (lo:(s+1:ℕ)≤q)(hi:q≤(s+2:ℕ))(hM:0≤M)(hk:0<κ)(hK:0<K):
    ∃C:ℝ,0<C ∧ ∀ᶠ D:ℝ in atTop,∀{n p m:ℕ}(P:RowLaw p)(A:Mat p) (I:Fin p→Set ℝ),
      0<n→0<p→1≤m→standardRows P→momentBound P q M→spectralBounds P κ K→
      (∀i j,(∑l,A i l*A j l)=correl P i j)→tailScale n p q≤exp (1-D)→
      ((wScale n p)^s≤exp (1-D) ∨ (s=2 ∧ ∀i j l,(∫x:Vec p,x i*x j*x l ∂(P:Measure _))=0))→
      (∀j,(I j).OrdConnected)→(∀j,I j⊆Icc (-truncationHeight p D) (truncationHeight p D))→
      ∀J:Finset (Fin p), |testedQm P (D*paperX n p)⁻¹ n m A {x|J⊆violations I x}|≤
      exp (C*m*log (exp 1*m*D)+C*m*log (1+(J.card:ℝ)))*(standardArray p).real {g|J⊆violations I (correlatedObservation A g)}:=by
  classical
  obtain ⟨C,cp,ev⟩:=actualJointEnvelope s ss lo hi hM hk hK (by norm_num:1≤(9:ℝ))
  refine ⟨C,cp,?_⟩
  filter_upwards [ev,eventually_ge_atTop (1:ℝ)] with D bound D1
  intro n p m P A I hn hp hm std mom spec fac tail reg ord width J
  let H:=truncationHeight p D
  have hn0:0≤H:=by dsimp [H,truncationHeight];positivity
  choose ends ez using fun j=>bounded_ends (ord j) hn0 (width j)
  obtain ⟨U,V,iu,iv,_,signed,_⟩:=commonSignedQm P A hk hK std spec fac (D*paperX n p)⁻¹ n m
  haveI:=iu;haveI:=iv
  have est:=bound P A I ends J U V hn hp hm rfl std mom spec fac tail reg hn0 ez (faceHeight hp D1) signed
  let e:Fin J.card↪Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  have ms:MeasurableSet {x|J⊆violations I x}:=by
    rw [union_choices ends e J (Finset.range_orderEmbOfFin J rfl)]
    exact MeasurableSet.iUnion (choices_measurable _ _)
  simpa only [signed _ ms] using est

theorem bounded_joint_envelope (h:ℕ→ℝ→ℝ) (B:ℝ) (hB:1≤B) (height:∀p,0<p→∀D,1≤D→0≤h p D ∧ 1+h p D≤B*D*sqrt (ell p)) (s:ℕ)(ss:2≤s){q M κ K:ℝ}
    (lo:(s+1:ℕ)≤q)(hi:q≤(s+2:ℕ))(hM:0≤M)(hk:0<κ)(hK:0<K):
    ∃C:ℝ,0<C ∧ ∀ᶠ D:ℝ in atTop,∀{n p m:ℕ}(P:RowLaw p)(A:Mat p) (I:Fin p→Set ℝ),
      0<n→0<p→1≤m→standardRows P→momentBound P q M→spectralBounds P κ K→
      (∀i j,(∑l,A i l*A j l)=correl P i j)→tailScale n p q≤exp (1-D)→
      ((wScale n p)^s≤exp (1-D) ∨ (s=2 ∧ ∀i j l,(∫x:Vec p,x i*x j*x l ∂(P:Measure _))=0))→
      (∀j,(I j).OrdConnected)→(∀j,I j⊆Icc (-h p D) (h p D))→
      ∀J:Finset (Fin p), |testedQm P (D*paperX n p)⁻¹ n m A {x|J⊆violations I x}|≤
      exp (C*m*log (exp 1*m*D)+C*m*log (1+(J.card:ℝ)))*(standardArray p).real {g|J⊆violations I (correlatedObservation A g)}:=by
  classical
  obtain ⟨C,cp,ev⟩:=actualJointEnvelope s ss lo hi hM hk hK hB
  refine ⟨C,cp,?_⟩
  filter_upwards [ev,eventually_ge_atTop (1:ℝ)] with D bound D1
  intro n p m P A I hn hp hm std mom spec fac tail reg ord width J
  let H:=h p D
  have hn0:0≤H:=(height p hp D D1).1
  choose ends ez using fun j=>bounded_ends (ord j) hn0 (width j)
  obtain ⟨U,V,iu,iv,_,signed,_⟩:=commonSignedQm P A hk hK std spec fac (D*paperX n p)⁻¹ n m
  haveI:=iu;haveI:=iv
  have est:=bound P A I ends J U V hn hp hm rfl std mom spec fac tail reg hn0 ez (height p hp D D1).2 signed
  let e:Fin J.card↪Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  have ms:MeasurableSet {x|J⊆violations I x}:=by
    rw [union_choices ends e J (Finset.range_orderEmbOfFin J rfl)]
    exact MeasurableSet.iUnion (choices_measurable _ _)
  simpa only [signed _ ms] using est

end SelfNormalized.RowCoefficient
