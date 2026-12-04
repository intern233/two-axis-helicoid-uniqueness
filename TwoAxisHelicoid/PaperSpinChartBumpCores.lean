import TwoAxisHelicoid.PaperSpinFiniteMorseCharts
import TwoAxisHelicoid.PaperSurfaceChartRegularCircles
import Mathlib.Geometry.Manifold.BumpFunction

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric InnerProductSpace
open scoped Topology Manifold ContDiff
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] [IsManifold Rplane ∞ Y]

/-- A finite family of genuine globally smooth coordinate cutoffs, equal to
the original charts on plane-open neighborhoods of compact cores, and
vanishing off the chosen open subset of the surface. -/
theorem finite_smooth_coordinate_cores {K O : Set Y} (compact : IsCompact K)
    (op : IsOpen O) (inc : K ⊆ O) :
    ∃ (J : Type) (_ : Fintype J) (a : J→Y) (V L : J→Set ℂ) (B : J→Y→ℂ),
    (∀ j,IsOpen (V j) ∧ IsCompact (L j) ∧ L j⊆V j ∧ V j⊆(chartAt ℂ (a j)).target) ∧
    (∀ j,ContMDiff Rplane Rplane ∞ (B j) ∧ HasCompactSupport (B j) ∧ tsupport (B j)⊆O ∧
      ∀ z∈V j,B j ((chartAt ℂ (a j)).symm z)=z) ∧
    ∀ x∈K,∃ j,x∈(chartAt ℂ (a j)).source ∧ (chartAt ℂ (a j)) x∈L j := by
  classical
  obtain ⟨β,hβ⟩ : ∃ β : (a:K) → SmoothBumpFunction Rplane (a:Y), ∀ a,tsupport (β a)⊆O := by
    choose b _ hb using fun a : K => (SmoothBumpFunction.nhds_basis_tsupport (I:=Rplane) (a:Y)).mem_iff.mp (op.mem_nhds (inc a.2))
    exact ⟨b,hb⟩
  let e (a : K) := chartAt ℂ (a:Y)
  let U (a : K) := (e a).target ∩ (e a).symm ⁻¹' interior {y : Y | β a y=1}
  have uo (a : K) : IsOpen (U a) := (e a).symm.isOpen_inter_preimage isOpen_interior
  have zu (a : K) : e a a ∈ U a := by
    have zs := mem_chart_source ℂ (a:Y)
    refine ⟨(e a).map_source zs,?_⟩
    change (e a).symm (e a (a:Y)) ∈ interior {y : Y | β a y = 1}
    rw [(e a).left_inv zs,mem_interior_iff_mem_nhds]
    exact (β a).eventuallyEq_one
  choose r hr sub using fun a : K => Metric.mem_nhds_iff.mp ((uo a).mem_nhds (zu a))
  let C (a : K) := (e a).source ∩ (e a) ⁻¹' ball (e a a) (r a/2)
  obtain ⟨s,cover⟩ := compact.elim_finite_subcover C
    (fun a => (e a).isOpen_inter_preimage isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_chart_source ℂ x,mem_ball_self (half_pos (hr ⟨x,hx⟩))⟩)
  let bfun (a : K) (y : Y) := β a y • e a y
  refine ⟨s,inferInstance,(fun i=>(i.1:Y)),(fun i=>U i.1),(fun i=>closedBall (e i.1 i.1) (r i.1/2)),
    (fun i=>bfun i.1),?_,?_,?_⟩
  · intro i
    exact ⟨uo _,isCompact_closedBall _ _,(closedBall_subset_ball (half_lt_self (hr _))).trans (sub _),inter_subset_left⟩
  · intro i
    refine ⟨(β i.1).contMDiff_smul (fun y hy=>(smoothSurfaceChart_at (i.1:Y) hy).contMDiffWithinAt),
      (β i.1).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _),
      (tsupport_smul_subset_left _ _).trans (hβ i.1),?_⟩
    intro z hz
    change β i.1 ((e i.1).symm z) • (e i.1) ((e i.1).symm z)=z
    rw [show β i.1 ((e i.1).symm z)=1 from interior_subset (s:={y : Y | β i.1 y=1}) hz.2,one_smul,(e i.1).right_inv hz.1]
  · intro x hx
    obtain ⟨a,mem,atx⟩ := mem_iUnion₂.mp (cover hx)
    exact ⟨⟨a,mem⟩,atx.1,ball_subset_closedBall atx.2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_smooth_coordinate_cores
