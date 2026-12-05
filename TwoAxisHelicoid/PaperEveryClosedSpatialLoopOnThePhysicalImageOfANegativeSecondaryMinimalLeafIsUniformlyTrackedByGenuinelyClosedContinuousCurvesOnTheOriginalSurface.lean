import TwoAxisHelicoid.PaperAlongAnyNegativeSecondaryCanonicalCoverTheWholePhysicalOriginalSurfaceInOneFixedBallAtEveryMarkIsEventuallyContainedInOneActualEmbeddedTangentGraph
import TwoAxisHelicoid.PaperUniformClosedLoopTracking
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff
/-- True multiplicity one lets one close the material tracking loop on the
same original surface, with uniformly prescribed pointwise error. -/
theorem RegularCenteredMaterialTrack.all_closed_loops_in_the_spatial_image_of_a_negative_secondary_cover_have_genuinely_closed_uniform_original_material_approximations
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(domain:Ω=univ ∨ Ω=ball (0:ℂ) 1)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z))
    (trial:∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆Ω ∧
      (∫z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2)<0):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let X:=coordinateToEuclidean ∘ F
    ∀γ:C(unitInterval,E3),γ 0=γ 1 → (∀u,γ u∈X '' Ω) → ∀ε>0,
      ∀ᶠ i in (l:Filter ℕ),∃α:C(unitInterval,s.carrier),α 0=α 1 ∧ ∀u,dist (Z i (α u)) (γ u)<ε := by
  intro Z X γ closed inside
  let N:=ν ∘ coordinateToEuclidean ∘ s.position
  let _:Nonempty s.carrier:=⟨q 0⟩
  apply uniformly_track_closed_loop_from_short_original_paths Z γ closed
  · intro j ε ep
    obtain ⟨z,iz,eq⟩:=inside j
    obtain ⟨Q,u,iu,atU,_⟩:=track.germ z iz
    have lim:=coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at iu)
    have atγ:coordinateToEuclidean (Q.position u)=γ j:=atU.trans eq
    filter_upwards [Metric.tendsto_nhds.mp lim ε ep] with i ih
    exact ⟨Q.parameter i u,atγ ▸ ih⟩
  · intro j ε ep
    obtain ⟨z,iz,eq⟩:=inside j
    obtain ⟨r,B,D,rp,space,graphs⟩:=track.a_negative_canonical_cover_has_one_true_original_tangent_graph_containing_every_material_point_of_a_fixed_ball_at_each_mark finer bp normal domain geom trial z iz
    let δ:=min r (ε/10)
    have dp:0<δ:=lt_min rp (by positivity)
    have dr:δ≤r:=min_le_left _ _
    have de:δ≤ε/10:=min_le_right _ _
    refine ⟨δ,dp,by linarith,?_⟩
    filter_upwards [graphs] with i row p v pn vn
    have pz:dist (Z i p) (X z)<r:=eq ▸ pn.trans_le dr
    have vz:dist (Z i v) (X z)<r:=eq ▸ vn.trans_le dr
    obtain ⟨G,all⟩:=row p pz
    obtain ⟨u,iu,eu⟩:=all v vz
    have ud:u∈ball 0 D:=ball_subset_ball (show D/2≤D by linarith) iu
    have normU:‖u‖≤dist (Z i v) (Z i p):=by
      have norm:=(normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le
        (coordinateToEuclidean (b i • s.position (G.parameter u))-coordinateToEuclidean (b i • s.position p))
      rw [G.projection u ud,eu] at norm
      simpa only [Z,centeredCurvatureDilation,map_smul,map_sub,smul_sub,dist_eq_norm,sub_sub_sub_cancel_right] using norm
    have small:‖u‖<2*δ:=normU.trans_lt ((dist_triangle _ (γ j) _).trans_lt (by rw [dist_comm (γ j)];linarith))
    let V:=ball (0:normalReferencePlane (N p)) (2*δ)
    have sub:V⊆ball 0 D:=ball_subset_ball (by linarith)
    have pc:IsPathConnected (G.parameter '' V):=(isPathConnected_ball (x:=(0:normalReferencePlane (N p))) (by positivity :0<2*δ)).image' (G.continuous.mono sub)
    have path:=pc.joinedIn p ⟨0,mem_ball_self (by positivity),G.center⟩ v ⟨u,mem_ball_zero_iff.mpr small,eu⟩
    apply path.mono
    rintro _ ⟨w,iw,rfl⟩
    have travel:=G.travel w (sub iw)
    have bound:dist (Z i (G.parameter w)) (Z i p)≤4*‖w‖:=by
      simpa only [Z,centeredCurvatureDilation,map_smul,map_sub,smul_sub,dist_eq_norm,sub_sub_sub_cancel_right] using travel
    exact (dist_triangle _ (Z i p) _).trans_lt (by have sz:=mem_ball_zero_iff.mp iw;linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.all_closed_loops_in_the_spatial_image_of_a_negative_secondary_cover_have_genuinely_closed_uniform_original_material_approximations
