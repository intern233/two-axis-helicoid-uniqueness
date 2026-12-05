import TwoAxisHelicoid.PaperAlongAnyNegativeSecondaryCanonicalCoverTheWholePhysicalOriginalSurfaceInOneFixedBallAtEveryMarkIsEventuallyContainedInOneActualEmbeddedTangentGraph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
/-- The fixed oriented source normal has a unique signed limit; arrows of
distinct material sequences cannot approach opposite sides of the tangent
plane on a negative-test leaf. -/
theorem RegularCenteredMaterialTrack.the_oriented_original_normal_has_a_uniform_signed_spatial_limit_at_every_mark_of_a_negative_canonical_cover
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(domain:Ω=univ ∨ Ω=ball (0:ℂ) 1)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z))
    (trial:∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆Ω ∧
      (∫z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2)<0):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let X:=coordinateToEuclidean ∘ F
    let N:=ν ∘ coordinateToEuclidean ∘ s.position
    ∀z∈Ω,∃n:E3,‖n‖=1 ∧ ∀ε>0,∃d>0,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) (X z)<d → dist (N v) n<ε := by
  intro Z X N z iz
  obtain ⟨Q,u,iu,atU,_⟩:=track.germ z iz
  let p:=fun i=>Q.parameter i u
  have conv:Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 (X z)):=by
    change coordinateToEuclidean (Q.position u)=X z at atU
    rw [←atU];exact coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at iu)
  obtain ⟨_,one,_⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have sphere:sphere (0:E3) 1∈l.map (fun i=>N (p i)):=by
    change ∀ᶠ i in (l:Filter ℕ),N (p i)∈sphere (0:E3) 1
    exact Eventually.of_forall (fun i=>mem_sphere_zero_iff_norm.mpr (one (p i)))
  obtain ⟨n,ns,nl⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (l.map (fun i=>N (p i))) sphere
  have lim:Tendsto (fun i=>N (p i)) (l:Filter ℕ) (𝓝 n):=nl
  obtain ⟨r,B,D,rp,room,graphs⟩:=track.a_negative_canonical_cover_has_one_true_original_tangent_graph_containing_every_material_point_of_a_fixed_ball_at_each_mark finer bp normal domain geom trial z iz
  refine ⟨n,mem_sphere_zero_iff_norm.mp ns,?_⟩
  intro ε ep
  let J:=|B|+1
  have jp:0<J:=by dsimp [J];positivity
  have bj:B≤J:=(le_abs_self B).trans (by dsimp [J];linarith)
  let d:=min r (ε/(24*J))
  have dp:0<d:=lt_min rp (div_pos ep (by positivity))
  have cost:d*(24*J)≤ε:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨d,dp,?_⟩
  filter_upwards [graphs,Metric.tendsto_nhds.mp conv d dp,Metric.tendsto_nhds.mp lim (ε/2) (half_pos ep)] with i row near center v vn
  obtain ⟨G,all⟩:=row (p i) (near.trans_le (min_le_left _ _))
  obtain ⟨m,im,eq⟩:=all v (vn.trans_le (min_le_left _ _))
  have md:m∈ball 0 D:=ball_subset_ball (by linarith) im
  have tilt:=G.normal_change m md
  change ‖N (G.parameter m)-N (p i)‖≤4*B*‖m‖ at tilt
  rw [eq] at tilt
  have proj:=G.projection m md
  have bound:‖m‖≤dist (Z i v) (Z i (p i)):=by
    have low:=(normalReferencePlane (N (p i))).norm_orthogonalProjectionOnto_apply_le
      (coordinateToEuclidean (b i • s.position (G.parameter m))-coordinateToEuclidean (b i • s.position (p i)))
    rw [proj,eq] at low
    simpa only [Z,centeredCurvatureDilation,map_smul,map_sub,smul_sub,dist_eq_norm,sub_sub_sub_cancel_right] using low
  have close:‖m‖<2*d:=bound.trans_lt ((dist_triangle _ (X z) _).trans_lt (by rw [dist_comm (X z)];linarith))
  have bnd:4*B*‖m‖≤4*J*‖m‖:=mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg m)
  have upper:=mul_le_mul_of_nonneg_left close.le (show 0≤4*J by positivity)
  have tri:=dist_triangle (N v) (N (p i)) n
  rw [dist_eq_norm (N v) (N (p i))] at tri
  linarith only [tri,tilt,bnd,upper,cost,center,ep]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.the_oriented_original_normal_has_a_uniform_signed_spatial_limit_at_every_mark_of_a_negative_canonical_cover
