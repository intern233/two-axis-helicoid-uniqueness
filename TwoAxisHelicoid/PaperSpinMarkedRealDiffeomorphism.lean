import TwoAxisHelicoid.PaperSpinMarkedTimeSurface

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Manifold Topology Metric
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)

variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Z] {F : X→Z}
variable (S : SpinMarkedHolomorphicCover F) (src : ∀ x, SpinReferenceAnalytic (S.patch x).src) (t : Icc (0:ℝ) 1)

include src

theorem SpinMarkedHolomorphicCover.forget_smooth : ContMDiff Rp Rp ∞ (S.forget t) := by
  intro y
  let x := S.forget t y
  let A := S.patch x
  obtain ⟨W⟩ := spinPhysicalChartWindow_exists A t.2
  let u : W.time := ⟨t.1,W.center_time⟩
  let e : OpenPartialHomeomorph (S.Fiber t) ℂ := W.chart u
  have ha : SpinReferenceAnalytic e := S.member_analytic t ⟨x,t.1,W,W.center_time,rfl⟩
  have hy : y∈e.source := W.physical_in_source u (by change x∈W.physical; simpa only [A,S.center] using W.center_inside)
  have hz : e y∈e.target := e.map_source hy
  have hs : (W.plane u).symm (e y) ∈ A.src.target := (W.inverse_valid u _ (ball_subset_closedBall hz)).1
  have hfwd := spinComplexChart_smoothReal (ha.forward y hy)
  have hinv := (W.plane_inverse_smooth (t:=u) t.2 (z:=e y) (ball_subset_closedBall hz)).contMDiffAt
  have hold := spinComplexChart_smoothReal ((src x).inverse _ hs)
  have d := hold.comp y (hinv.comp y hfwd)
  apply d.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hy] with a aIn
  exact (e.left_inv aIn).symm

theorem SpinMarkedHolomorphicCover.mark_smooth : ContMDiff Rp Rp ∞ (S.forget t).symm := by
  intro x
  let A := S.patch x
  obtain ⟨W⟩ := spinPhysicalChartWindow_exists A t.2
  let u : W.time := ⟨t.1,W.center_time⟩
  let e : OpenPartialHomeomorph (S.Fiber t) ℂ := W.chart u
  have ha : SpinReferenceAnalytic e := S.member_analytic t ⟨x,t.1,W,W.center_time,rfl⟩
  have hx : x∈(W.chart u).source := W.physical_in_source u (by simpa only [A,S.center] using W.center_inside)
  have hz : W.chart u x∈(W.chart u).target := (W.chart u).map_source hx
  have dsrc := spinComplexChart_smoothReal ((src x).forward _ hx.1)
  have hU : A.src x∈A.src.target ∩ W.data.disk := ⟨A.src.map_source hx.1,W.chart_source_disk u hx⟩
  have dplane := ((W.plane_smooth (t:=u) t.2).contDiffAt ((A.src.open_target.inter W.data.disk_open).mem_nhds hU)).contMDiffAt
  have d := (spinComplexChart_smoothReal (ha.inverse (W.chart u x) hz)).comp x (dplane.comp x dsrc)
  apply d.congr_of_eventuallyEq
  filter_upwards [(W.chart u).open_source.mem_nhds hx] with a aIn
  exact ((W.chart u).left_inv aIn).symm

def SpinMarkedHolomorphicCover.realDiffeomorph : S.Fiber t ≃ₘ^∞⟮Rp,Rp⟯ X where
  toEquiv := (S.forget t).toEquiv
  contMDiff_toFun := S.forget_smooth src t
  contMDiff_invFun := S.mark_smooth src t

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMarkedHolomorphicCover.realDiffeomorph
