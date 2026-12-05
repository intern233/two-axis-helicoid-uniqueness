import TwoAxisHelicoid.PaperEveryArbitraryOriginalSurfaceHasAnActualBlowdownWithANonzeroSingularityOrASingleLeafAvoidingEveryFullFlatPlane
import TwoAxisHelicoid.PaperOriginalUnboundedAreaRatiosForceDivergentAreaOnEveryDistantShellAndPhysicalConcentrationOnEverySphere
import TwoAxisHelicoid.PaperArbitrarySingleShellFiniteEnergy
import TwoAxisHelicoid.PaperInfiniteOriginalTiltFromNonflatLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure

/-- A global upper bound for centered open-ball area ratios bounds the
original regularized radial tilt energy. -/
theorem bounded_original_open_ball_area_ratios_force_finite_regularized_radial_tilt
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){B:ℝ}
    (bound:∀r:ℝ,0<r → s.physicalRiemannianArea.real ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 r)≤B*r^2):
    let X:=coordinateToEuclidean ∘ s.position
    (s.physicalRiemannianArea.withDensity (fun p=>ENNReal.ofReal (regularizedPhysicalRadialTilt (X p) (N (X p))))) univ<⊤:=by
  intro X
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  let _:=s.physical_sigmaCompactSpace
  let μ:=s.physicalRiemannianArea
  let _ : IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  let ν:=μ.withDensity (fun p=>ENNReal.ofReal (regularizedPhysicalRadialTilt (X p) (N (X p))))
  have prop:IsProperMap X:=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨C,cn,cap⟩:=s.original_radial_energy_thin_ball_bound (t:=2) (by norm_num) _ nc nu orth
  have uniform:∀ᶠ R:ℝ in atTop,ν {p|‖X p‖≤R}≤ENNReal.ofReal (9*C*B):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    let P:=X ⁻¹' ball 0 (3*R)
    have fin:μ P<⊤:=(measure_mono (preimage_mono ball_subset_closedBall)).trans_lt (prop.isCompact_preimage (isCompact_closedBall 0 _)).measure_lt_top
    have bounded:μ P≤ENNReal.ofReal (B*(3*R)^2):=by
      rw [←ENNReal.ofReal_toReal fin.ne]
      exact ENNReal.ofReal_le_ofReal (bound (3*R) (by positivity))
    have inside:{p|R≤‖X p‖ ∧ ‖X p‖≤2*R}⊆P:=fun p hp=>mem_ball_zero_iff.mpr (by linarith [hp.2])
    calc
      ν {p|‖X p‖≤R} ≤ ENNReal.ofReal (C/R^2)*μ {p|R≤‖X p‖ ∧ ‖X p‖≤2*R}:=cap R rp
      _ ≤ ENNReal.ofReal (C/R^2)*ENNReal.ofReal (B*(3*R)^2):=mul_le_mul_of_nonneg_left ((measure_mono inside).trans bounded) bot_le
      _ = _:=by rw [←ENNReal.ofReal_mul (div_nonneg cn (sq_nonneg _))];congr 1;field_simp;ring
  exact (finite_radial_energy_vanishes_on_escaping_original_patches ν X prop.continuous.measurable tendsto_id ENNReal.ofReal_lt_top uniform).1.trans_lt ENNReal.ofReal_lt_top

/-- The whole physical area ratios of every properly embedded minimal
punctured torus are unbounded. No axes, end chart, or conformal filling
hypothesis is needed. -/
theorem every_original_embedded_minimal_punctured_torus_has_unbounded_whole_physical_ball_area_ratios
    (s:PaperSurface):
    ∀C:ℝ,∃r:ℝ,0<r ∧ C*r^2<s.physicalRiemannianArea.real ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 r):=by
  classical
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨a,l,S,L,A,sh,finer,_,_,blow,reg,hits,outside,m,_,alt⟩:=
    every_original_surface_has_an_actual_blowdown_with_a_nonzero_singularity_or_an_entirely_single_leaf_avoiding_every_genuine_flat_plane s normal
  by_cases singular:∃z∈S,z≠0
  · obtain ⟨z,sz,nz⟩:=singular
    exact s.one_nonzero_curvature_blowup_forces_unbounded_original_ball_area_ratios A.positive sh nz (blow z sz)
  have iso:S⊆{0}:=fun z sz=>not_ne_iff.mp (fun nz=>singular ⟨z,sz,nz⟩)
  rcases alt with ⟨z,sz,low,_⟩|⟨x,hx,_,_,_,nonflat⟩
  · have z0:z=0:=iso sz
    rw [z0,norm_zero] at low
    exact False.elim ((Real.exp_pos _).not_ge low)
  by_contra! fail
  obtain ⟨C,bound⟩:=fail
  have finite:=bounded_original_open_ball_area_ratios_force_finite_regularized_radial_tilt s normal bound
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨n,un,sheet,_⟩:=A.radially_tangent_leaf_affine_through_origin hx (fun y hy ny=>
    regular_limit_tangent_contains_radius_of_finite_energy finer sh A (A.leaf_subset_regular hx hy) ny reg hits outside _ nc nu orth finite)
  exact nonflat iso ⟨n,un,0,fun y hy=>(real_inner_comm _ _).trans (sheet y hy)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_embedded_minimal_punctured_torus_has_unbounded_whole_physical_ball_area_ratios
