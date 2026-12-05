import TwoAxisHelicoid.PaperFirstMergerUnitSupportMinimumForcesTrueSingularityOnSameSphere
import TwoAxisHelicoid.CompactMinimalBallHull
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The first closed reconnection component meets a genuine curvature
singularity on the unit sphere, or its nonplanar single regular attachment
plaque actually crosses its sphere in every chart neighborhood, even though
its tangent plane there equals the tangent plane of the sphere. -/
theorem FirstMergerRawBlowdown.singular_sphere_contact_or_true_two_sided_nonplanar_contact
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    let K:=connectedComponentIn (closedBall (0:E3) 1∩D.L) 0
    (∃y∈K,‖y‖=1 ∧ y∈D.P) ∨ (D.x∉D.P ∧
      (∀v:Fin 3→ℝ,v∈D.atlas.tangentPlane D.x ↔ inner ℝ (coordinateToEuclidean v) D.x=0) ∧
      (¬∃m:E3,‖m‖=1 ∧ ∀y∈D.atlas.leaf D.x,∀v∈D.atlas.tangentPlane y,inner ℝ (coordinateToEuclidean v) m=0) ∧
      ∀Q:ActualRegularLimitPatch s a D.l D.L D.x,∀U∈𝓝 (0:ℂ),
        (∃z∈U,‖coordinateToEuclidean (Q.position z)‖<1) ∧ (∃z∈U,1<‖coordinateToEuclidean (Q.position z)‖)):=by
  intro K
  by_cases bad:∃y∈K,‖y‖=1 ∧ y∈D.P
  · exact Or.inl bad
  right
  have off:D.x∉D.P:=fun h=>bad ⟨D.x,D.attachment_connected_to_origin_within_critical_ball,D.xunit,h⟩
  have no:¬IsLocalMinOn (fun y:E3=>‖y‖^2) D.L D.x:=fun m=>bad (D.a_support_minimum_forces_a_true_unit_singularity m)
  obtain ⟨plane,nonplanar⟩:=D.regular_attachment_tangent_and_nonplanar off
  refine ⟨off,plane,nonplanar,?_⟩
  intro Q U un
  let F:=coordinateToEuclidean ∘ Q.position
  have z0:(0:ℂ)∈ball 0 (1/4096:ℝ):=mem_ball_self (by norm_num)
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  constructor
  · by_contra! bound
    apply no
    apply eventually_nhdsWithin_iff.mpr
    have cov:=single_sheet_actual_patch_fills_nearby_support D.finer D.atlas ⟨D.supported,off⟩ (D.regular D.x off)
      D.hits _ nc unit orth (D.regular_neck_is_a_single_sheet off normal) Q un
    filter_upwards [cov] with y covers yl
    obtain ⟨z,zu,rfl⟩:=covers yl
    dsimp only [comp_apply]
    rw [D.xunit]
    exact pow_le_pow_left₀ zero_le_one (bound z zu) 2
  · by_contra! bound
    have har:HarmonicAt F 0:=(Q.harmonic 0 z0).comp_CLM coordinateToEuclidean
    have eq:fderiv ℝ F 0=coordinateToEuclidean.comp (fderiv ℝ Q.position 0):=
      (coordinateToEuclidean.hasFDerivAt.comp _ (Q.analytic 0 z0).differentiableAt.hasFDerivAt).fderiv
    have inj:Injective (fderiv ℝ F 0):=eq ▸ (surfaceCartesianEquiv.symm.injective.comp (Q.regular 0 z0))
    apply harmonic_immersion_no_local_distance_max har inj (0:E3)
    filter_upwards [un] with z zu
    simpa only [dist_zero_right,F,comp_apply,Q.center,D.xunit] using bound z zu
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.singular_sphere_contact_or_true_two_sided_nonplanar_contact
