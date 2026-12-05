import TwoAxisHelicoid.PaperRawIsolatedSecondaryAxialSingularStructure
import TwoAxisHelicoid.TwoAxisQuadraticDecayDichotomy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- The original two-axis surface cannot have quadratic curvature decay.
Any such global bound survives every change of physical scale, whereas
the isolated-origin analysis constructs a blowdown with a nonzero
singular point. -/
theorem raw_two_axis_curvature_radius_product_unbounded
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    ∀C R:ℝ,∃q:s.carrier,R≤‖coordinateToEuclidean (s.position q)‖ ∧
      C<‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q:=by
  intro C R
  by_contra! bounded
  let D:=|C|+1
  have dp:0<D:=by dsimp [D];linarith [abs_nonneg C]
  have cap:∀q:s.carrier,R≤‖coordinateToEuclidean (s.position q)‖ →
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤D:=by
    intro q h
    exact (bounded q h).trans ((le_abs_self C).trans (by dsimp [D];linarith))
  let a(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have pos(n:ℕ):0<a n:=by dsimp [a];positivity
  have shr:Tendsto a atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j,S,L,l,mono,_,_,_,_,finer,bl,bd,ht,off,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos shr
  have sh:=shr.comp mono.tendsto_atTop
  have iso:=quadratic_decay_implies_blowdown_S_subset_origin s dp cap A.positive sh bl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,B,_,_,⟨z,sz,nz⟩,sh',_,_,_,_,_,_,bl',_⟩:=
    raw_isolated_axes_have_secondary_axial_singularity_structure s horizontal vertical finer sh A iso bl bd ht off
  exact nz (quadratic_decay_implies_blowdown_S_subset_origin s dp cap B.positive sh' bl' sz)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_two_axis_curvature_radius_product_unbounded

