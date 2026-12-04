import TwoAxisHelicoid.PaperCompactBoundaryMorseSweep
import TwoAxisHelicoid.PaperSpinRadicalRegularLevel
import TwoAxisHelicoid.PaperGeneralSpinHomologyClauses
import TwoAxisHelicoid.PaperCompactSurfaceSingularH1Finite

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology Manifold ContDiff BigOperators

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y] [CompactSpace Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

/-- The actual mod-two geometric intersection form on a compact surface has zero
radical. A representing embedded multicurve in the radical bounds a regular
sublevel, whose boundary class vanishes by Morse transport in singular homology. -/
theorem compact_spin_surface_intersection_nondegenerate
    (x : geometricSingularH1 Y)
    (zero : spinSurfaceIntersection (spinAllSurfaceEmbeddedGenerators E μ sq) x=0) : x=0 :=by
  obtain ⟨J,fJ,u,apart,eq⟩:=every_class_is_disjoint_embedded_sum E μ sq x
  let gen:=spinAllSurfaceEmbeddedGenerators E μ sq
  have van : spinSurfaceIntersection gen (∑j,(u j).homology)=0:=by
    change spinSurfaceIntersection gen (spinEmbeddedTotalH1 u)=0
    rw [eq];exact zero
  obtain ⟨g,sg,level,regular⟩:=radical_embedded_multicurve_global_smooth_regular_level gen u apart van
  have boundary:=h1_boundary_of_compact_regular_sublevel sg (isClosed_Iic.preimage sg.continuous).isCompact
    (fun y z=>⟨y,mem_chart_source ℂ y,regular y z⟩)
  rw [level] at boundary
  exact h1_realized_total_unique ⟨J,fJ,u,apart,rfl,eq⟩ boundary

/-- The sign convention in Definition 8.1(5): this is the real normalized
Gauss sum, evaluated on the quadratic refinement of the given spin bundle. -/
def compactSurfaceSpinArf : ℝ :=
  compactSingularH1NormalizedGaussSum (surfaceSpinHomologyQuadratic E μ sq)

/-- Definition 8.1(5), including that the normalized sum belongs to the
two stated signs, with no genus restriction. -/
theorem paper_definition_8_1_part_5_all_compact_surfaces :
    compactSurfaceSpinArf E μ sq=1 ∨ compactSurfaceSpinArf E μ sq= -1 :=by
  let q:=surfaceSpinHomologyQuadratic E μ sq
  let b:=spinSurfaceIntersection (spinAllSurfaceEmbeddedGenerators E μ sq)
  let B : geometricSingularH1 Y →+ geometricSingularH1 Y →+ ZMod 2 :=
    {toFun:=fun x=>(b x).toAddMonoidHom
     map_zero':=by ext y;change b 0 y=0;rw [map_zero];rfl
     map_add':=fun x y=>by ext z;change b (x+y) z= b x z+b y z;rw [map_add];rfl}
  have law:= (paper_lemma_8_2_part_2_all_surfaces E μ sq).2
  have q0:q 0=0:=by
    have h:=law 0 0
    simpa using h
  apply compactSingularH1NormalizedGaussSum_is_sign q B q0 law
  intro x ne zero
  apply ne
  apply compact_spin_surface_intersection_nondegenerate E μ sq x
  ext y
  exact congrArg (fun f : geometricSingularH1 Y →+ ZMod 2=>f y) zero
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_spin_surface_intersection_nondegenerate
#print axioms TwoAxisHelicoid.Paper.paper_definition_8_1_part_5_all_compact_surfaces
