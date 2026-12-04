import TwoAxisHelicoid.PaperSpinCompactFillingExterior
import TwoAxisHelicoid.PaperSpinRefinementBiholomorphism
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex
open scoped Topology ContDiff Manifold BigOperators SmoothPlanarSpin
local notation "P" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]

theorem spin_null_multicurve_bounds_compact_regular_domain (gen:spinEmbeddedCirclesGenerate Y)
    {J:Type} [Fintype J] (u:J→SpinEmbeddedCircle Y) (apart:spinEmbeddedFamilyApart u) (null:spinEmbeddedTotalH1 u=0):
    ∃f:Y→ℝ,ContMDiff P 𝓘(ℝ) ∞ f ∧ f ⁻¹' {0}=⋃j,range (u j).curve.map ∧
      (∀y,f y=0→spinSurfaceRegularAt f y) ∧ IsCompact (f ⁻¹' Iic 0):=by
  classical
  obtain ⟨f,sf,zero,reg⟩:=null_embedded_multicurve_global_smooth_regular_level gen u apart null
  have rz (y:Y) (fy:f y=0):spinSurfaceRegularAt f y:=⟨y,mem_chart_source ℂ _,reg _ fy⟩
  obtain ⟨K,ck,core,localize⟩:=finite_null_circle_family_has_compact_homological_support (fun j=>(u j).curve.map) null
  obtain ⟨v,lift,nullV⟩:=localize K (Subset.rfl)
  have all {p q:Y} (hp:p∉K) (hq:q∉K):=spin_exterior_sign_of_compact_filling u apart f sf rz zero K ck core v lift nullV hp hq
  by_cases whole:∀y,y∈K
  · exact ⟨f,sf,zero,rz,ck.of_isClosed_subset (isClosed_Iic.preimage sf.continuous) (fun y _=>whole y)⟩
  push Not at whole
  obtain ⟨p,pk⟩:=whole
  by_cases neg:f p<0
  · let g (y:Y):= -f y
    have sg:ContMDiff P 𝓘(ℝ) ∞ g:=sf.neg
    have eq:g ⁻¹' {0}=f ⁻¹' {0}:=Set.ext (fun y=>neg_eq_zero)
    refine ⟨g,sg,eq.trans zero,?_,ck.of_isClosed_subset (isClosed_Iic.preimage sg.continuous) ?_⟩
    · intro y gy
      obtain ⟨a,ys,nz⟩:=rz y (neg_eq_zero.mp gy)
      refine ⟨a,ys,?_⟩
      let c:=chartAt ℂ a
      change fderiv ℝ (fun z=> -(f ∘ c.symm) z) (c y)≠0
      rw [fderiv_fun_neg]
      exact neg_ne_zero.mpr nz
    · intro y hy
      by_contra out
      have sh:=all pk out
      have pos:0≤f y:=neg_nonpos.mp hy
      simp [spinSignBit,neg,not_lt_of_ge pos] at sh
  · refine ⟨f,sf,zero,rz,ck.of_isClosed_subset (isClosed_Iic.preimage sf.continuous) ?_⟩
    intro y hy
    by_contra out
    have nz:f y≠0:=by
      intro eq
      have mem:y∈⋃j,range (u j).curve.map:=zero ▸ (show y∈f ⁻¹' {0} from eq)
      obtain ⟨j,h⟩:=mem_iUnion.mp mem
      exact out (core j h)
    have yn:f y<0:=lt_of_le_of_ne hy nz
    have sh:=all pk out
    simp [spinSignBit,neg,yn] at sh

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq:IsSurfaceSpinSquare E μ)

include sq in
theorem spinAllSurfaceEmbeddedGenerators : spinEmbeddedCirclesGenerate Y:=by
  let :LocallyPathConnectedSpace Y:=ChartedSpace.locallyPathConnectedSpace ℂ Y
  let :PathConnectedSpace Y:=PathConnectedSpace.of_locallyPathConnectedSpace
  exact connected_spin_surface_generated_by_embedded_circles E μ sq

theorem spin_null_embedded_vanishes_all_surfaces:nullEmbeddedSpinVanishes E μ sq:=by
  intro J fi u apart null
  obtain ⟨f,sf,zero,rz,ck⟩:=spin_null_multicurve_bounds_compact_regular_domain (spinAllSurfaceEmbeddedGenerators E μ sq) u apart null
  have real:=spin_boundary_of_compact_regular_sublevel E μ sq sf ck rz
  rw [zero] at real
  exact spin_realized_total_unique E μ sq ⟨J,fi,u,apart,rfl,rfl⟩ real

theorem spin_unique_quadratic_refinement_all_surfaces:
    ∃!Q:geometricSingularH1 Y→ZMod 2,representsActualEmbeddedSpin E μ sq Q ∧
      ∀x y,Q (x+y)=Q x+Q y+spinSurfaceIntersection (spinAllSurfaceEmbeddedGenerators E μ sq) x y:=
  (geometric_spin_descent_iff_null_embedded_spin E μ sq _).mpr (spin_null_embedded_vanishes_all_surfaces E μ sq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_null_multicurve_bounds_compact_regular_domain
#print axioms TwoAxisHelicoid.Paper.spin_null_embedded_vanishes_all_surfaces
#print axioms TwoAxisHelicoid.Paper.spin_unique_quadratic_refinement_all_surfaces
