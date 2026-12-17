import SinglePhysicalCore
open MeasureTheory Real Set Filter
open scoped BigOperators ContDiff Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeDensityChart EmpiricalReservoir EmpiricalOrdinary
open EmpiricalPrice (spectralClass)
open PolynomialBandShift (Frame)
structure RankGeometry where
  lower : ℝ
  upper : ℝ
  cutoff : ℝ
  gap : ℝ
  lower_pos : 0<lower
  upper_pos : 0<upper
  cutoff_pos : 0<cutoff
  gap_nonnegative : 0≤gap
  gap_lt : gap<1

def NextGeometry {p k}(F:Frame p k 4)(D:ℝ)(s t:RankGeometry):Prop:=
  ChosenPass F D s.cutoff s.gap t.lower t.upper t.cutoff t.gap

def RawAt {p k}[NeZero p](F:Frame p k 4)(D:ℝ)(g:RankGeometry)(η:ℝ)(B:RankSymbol p):Prop:=
  RawPrimitive F B D g.lower g.upper g.cutoff g.gap η

/-- A smooth continuation agreeing with the actual moment families in an open
neighborhood of the fixed compact, with one unperturbed population expansion.
There is no uniform statement over arbitrary spectra or empirical hierarchies. -/
def PhysicalAt {p k}[NeZero p](F:Frame p k 4)(D:ℝ)(s:RankGeometry)(η:ℝ)(B:RankSymbol p)(flag:Bool):Prop:=
  ∃(c:Family0 p)(k4:Family4 p)(g:Family33 p)(w:EV k×(ℝ×ℝ)→Vec p)(O:Set (EV k×(ℝ×ℝ)))(R:ℝ),
    SignedFamilies B flag c k4 g ∧ ContDiff ℝ 2 w ∧ (∀v,R<‖v‖→∀j,w v j=1) ∧ IsOpen O ∧
    packedCoefficientClass F (spectralClass p s.lower s.upper η 1) (1+sqrt k)⊆O ∧
    EqOn w (fun z=>qcalibratedWidth (scatterRadius p) (toScatter0 c) (toScatter4 k4) (toScatter33 g) (packedChart F z)) O ∧
    SingleCubeCore F B D s.lower s.upper s.cutoff s.gap η flag w

theorem physical_at_chosen (p:ℕ){k:ℕ}(F:Frame (p+1) k 4){D η:ℝ}(dp:0<D)(ep:0<η)(eu:η≤1/2)
    (g child:RankGeometry)(next:NextGeometry F D g child)(B:RankSymbol (p+1))(flag:Bool)
    (raw:RawAt F (2*(D+1)) child η B)(model:PhysicalAt F D g η B flag):
    ∀W:ℝ,0<W→PhysicalPrimitive F B D g.lower g.upper g.cutoff g.gap η W flag:=by
  haveI:NeZero k:=⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (packedLin F (0:Fin (p+1))).isLt)⟩
  obtain ⟨c,k4,h,w,O,R,rep,wd,ct,op,inc,eq,core⟩:=model
  intro W wp
  apply physical_from_single_smooth_cube F B g.cutoff_pos g.gap_nonnegative g.gap_lt flag
  exact charted_from_chosen_core p F B dp g.lower_pos g.upper_pos g.cutoff_pos g.gap_nonnegative g.gap_lt ep eu wp
    child.lower_pos child.upper_pos next raw flag c k4 h rep w wd ct op inc eq core

theorem choose_geometry {p k:ℕ}[NeZero p](F:Frame p k 4){D:ℝ}(dp:0<D)(g:RankGeometry):∃child,NextGeometry F D g child:=by
  obtain ⟨c,u,i,I,cp,u0,u1,ip,Ip,pass⟩:=inherit_native F dp g.cutoff_pos g.gap_nonnegative g.gap_lt
  exact ⟨⟨i,I,c,u,ip,Ip,cp,u0,u1⟩,pass⟩

/-- The bias symbol is selected only after the original bounded population
and its two empirical parameter classes have been determined. A single
compact continuation can therefore be used on their finite union. No fourth
parameter class, universal global bias continuation, or independently
calibrated observations are required. -/
theorem prepivot_rate_from_three_classes {p:ℕ}[NeZero p]{η M κ K b ρ:ℝ}
    (ep:0<η)(eu:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1)
    (signed:∀k:ℕ,∀F:Frame p k 4,∀D:ℝ,0<D→∀g₀ g₁ g₂:RankGeometry,
      NextGeometry F D g₀ g₁→NextGeometry F (2*(D+1)) g₁ g₂→∃B:RankSymbol p,
      RawAt F (2*(D+1)) g₁ η B ∧ RawAt F (2*(2*(D+1)+1)) g₂ (η/2) B ∧
      PhysicalAt F D g₀ η B true ∧ PhysicalAt F (2*(D+1)) g₁ (η/2) B false):
    FixedEmpiricalRate p (fun _ _=>prepivot) 6 2 η M κ K b ρ 4:=by
  cases p with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ p=>
    apply prepivot_rate_from_program (p+1) ep eu mp kp Kp bp r1
    intro k F D i I c u dp ip Ip cp up ul
    let g₀:RankGeometry:=⟨i,I,c,u,ip,Ip,cp,up,ul⟩
    have ds:0<2*(D+1):=by positivity
    have hs:η/2≤1/2:=by linarith only [ep,eu]
    obtain ⟨g₁,one⟩:=choose_geometry F dp g₀
    obtain ⟨g₂,two⟩:=choose_geometry F ds g₁
    obtain ⟨B,r1',r2',p0,p1⟩:=signed k F D dp g₀ g₁ g₂ one two
    have at0:=physical_at_chosen p F dp ep eu g₀ g₁ one B true r1' p0
    have at1:=physical_at_chosen p F ds (half_pos ep) hs g₁ g₂ two B false r2' p1
    have first:=first_chosen_program F B (half_pos ep) g₂.lower_pos two r2' at1
    exact second_chosen_program F B ep g₁.lower_pos one r1' first at0
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.prepivot_rate_from_three_classes
