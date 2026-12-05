import TwoAxisHelicoid.PaperTheExactInitiallyDetachedMaterialSeedOfAnyFirstMergerHasItsOwnUniformPositiveRadiusNormalProjectionDiskAcrossTheNormalizedOrigin
import TwoAxisHelicoid.PaperOneRegularPhysicalLiftForcesUniquenessOnTheEntireConnectedParameterSet
import TwoAxisHelicoid.PaperEveryStrictSignedNormalLatitudeOccursExactlyArbitrarilyFarOutOnAnyUnmarkedOriginalMinimalPuncturedTorus
import TwoAxisHelicoid.PaperExhaustionByDistinguishedBallComponents
import TwoAxisHelicoid.PaperUniformTrueEquatorialProjectionChartsLiftEverySmallComplexDisplacementAtEveryDistantMaterialRadius
import TwoAxisHelicoid.PaperGeometricUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- A uniform disk of transverse single-valued material sections cannot contain the initially detached seed once its radius passes the merger threshold. Its graph would capture the original core component and hence a fixed point with a tangent plane parallel to the projection axis. -/
theorem a_transverse_projection_section_through_the_designated_first_merger_seed_cannot_cover_any_fixed_disk_of_radius_strictly_greater_than_one
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:PhysicalFirstMergerSequence s core a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){n:E3}(nu:‖n‖=1) {R:ℝ}(wide:1<R) :
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (q:s.carrier)=>a i • X q
    let P:=concentrationPlaneProjection nu
    ∀ᶠ i:ℕ in atTop, ¬∃φ:ℂ→s.carrier,ContinuousOn φ (ball 0 R) ∧
      (∀z∈ball 0 R,P (Y i (φ z))=z ∧ inner ℝ n (N (X (φ z)))≠0) ∧
      D.point i∈φ '' ball 0 R := by
  intro X Y P
  let b:ℝ:=(1+R)/2
  have b1:1<b:=by dsimp only [b];linarith
  have bR:b<R:=by dsimp only [b];linarith
  have bpos:=zero_lt_one.trans b1
  have raw : IsEmbeddedMinimalPuncturedTorus s.image := ⟨s,rfl⟩
  obtain ⟨T,hT⟩:=geometric_unit_normal_has_induced_atlas raw normal
  obtain ⟨q,qe⟩:=(every_signed_interior_latitude_is_realized_exactly_at_infinity_on_every_unmarked_original_minimal_punctured_torus raw normal hT n nu 0 (by constructor <;> norm_num)).exists
  obtain ⟨q₀,qeq⟩:=q.property
  have perpendicular : inner ℝ n (N (X q₀))=0 := by change X q₀=(q:E3) at qeq;rw [qeq];exact qe
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have xc : Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  obtain ⟨B,bp,catchall⟩:=compact_set_eventually_in_distinguished_ball_component X xc core (isCompact_singleton (x:=q₀))
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have loc:=(the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s (N ∘ X) nc unit orth nu).2
  filter_upwards [D.shrinks.eventually_lt_const (show 0<b/B by positivity)] with i small
  let V:=connectedComponentIn ((Y i) ⁻¹' ball 0 b) core
  have ap:=D.positive i
  have scale (q:s.carrier) : ‖Y i q‖=a i*‖X q‖:=by simp only [Y,norm_smul,Real.norm_of_nonneg ap.le]
  have balls : X ⁻¹' ball 0 (b/(a i))=(Y i) ⁻¹' ball 0 b := by
    ext q
    change dist (X q) 0<b/(a i) ↔ dist (Y i q) 0<b
    rw [dist_zero_right,dist_zero_right,scale,lt_div_iff₀ ap,mul_comm]
  have big : B≤b/(a i) := (le_div_iff₀ ap).mpr (by have h:=(lt_div_iff₀ bp).mp small;linarith only [mul_comm (a i) B,h])
  have qmem : q₀∈V := by dsimp only [V];rw [←balls];exact catchall _ big (mem_singleton q₀)
  have seed : D.point i∈V := (D.exactOpen i _).mpr b1
  rintro ⟨φ,cont,graph,z,zroom,atp⟩
  let Z := fun v:V=>P (Y i v.val)
  have Zc : Continuous Z := P.continuous.comp ((xc.const_smul (a i)).comp continuous_subtype_val)
  have zin(v:V):Z v∈ball 0 R:=by
    apply mem_ball_zero_iff.mpr
    have bound := (the_oriented_normal_plane_coordinate_preserves_projection_lengths_and_removes_the_axial_component nu (Y i v.val)).1
    rw [show ‖Z v‖=_ from bound,fixedNormalProjection_apply]
    have near: Y i v.val∈ball 0 b := connectedComponentIn_subset ((Y i) ⁻¹' ball 0 b) core v.property
    exact (projectedTangentVelocity_norm_le _ nu).trans_lt ((mem_ball_zero_iff.mp near).trans bR)
  let _ : PreconnectedSpace V:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  let f:C(V,s.carrier):=⟨φ ∘ Z,continuousOn_univ.mp (cont.comp Zc.continuousOn (fun v _=>zin v))⟩
  let g:C(V,s.carrier):=⟨Subtype.val,continuous_subtype_val⟩
  have same(v:V):P (X (f v))=P (X (g v)):=by
    have h: P (Y i (f v))=P (Y i (g v)) := (graph (Z v) (zin v)).1
    change P (a i • X (f v))=P (a i • X (g v)) at h
    simp only [map_smul] at h
    exact (smul_right_injective ℂ ap.ne') h
  let seedV:V:=⟨D.point i,seed⟩
  have vz : Z seedV=z := by change P (Y i (D.point i))=z;rw [←atp];exact (graph z zroom).1
  have start:f seedV=g seedV := by change φ (Z seedV)=D.point i;rw [vz,atp]
  have agree:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space (P ∘ X) loc f g (fun v=>(graph _ (zin v)).2) same seedV start
  let v:V:=⟨q₀,qmem⟩
  have nz : inner ℝ n (N (X (f v)))≠0 := (graph _ (zin v)).2
  rw [agree] at nz
  exact nz perpendicular
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_transverse_projection_section_through_the_designated_first_merger_seed_cannot_cover_any_fixed_disk_of_radius_strictly_greater_than_one
