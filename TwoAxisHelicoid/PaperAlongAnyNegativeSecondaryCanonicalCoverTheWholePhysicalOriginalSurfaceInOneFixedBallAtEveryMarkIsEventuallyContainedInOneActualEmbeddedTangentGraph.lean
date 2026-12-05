import TwoAxisHelicoid.PaperAnyNegativeCompactJacobiTestOnAGenuineSecondaryCanonicalCoverForcesEventualUniquenessOfEverySmallOriginalNormalFiberOnThatWholeLeaf
import TwoAxisHelicoid.PaperPhysicalComponentMeetsNormalLine
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
/-- In a fixed window about every negative-test leaf mark, *all* original
material lies on the same true tangent graph. Its center can be any original
point of the smaller window; the graph radius is independent of the index. -/
theorem RegularCenteredMaterialTrack.a_negative_canonical_cover_has_one_true_original_tangent_graph_containing_every_material_point_of_a_fixed_ball_at_each_mark
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(domain:Ω=univ ∨ Ω=ball (0:ℂ) 1)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z))
    (trial:∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆Ω ∧
      (∫z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2)<0):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let X:=coordinateToEuclidean ∘ F
    let N:=ν ∘ coordinateToEuclidean ∘ s.position
    ∀z∈Ω,∃ρ B D:ℝ,0<ρ ∧ 8*ρ<D ∧ ∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (Z i p) (X z)<ρ →
      ∃G:UniformTangentGraph (fun v=>b i • s.position v) N p B D,∀v:s.carrier,dist (Z i v) (X z)<ρ →
        v∈G.parameter '' ball 0 (D/2) := by
  intro Z X N z iz
  let n:=euclideanUnitChartNormal F z
  let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
  let T:=fun i v=>b i • coordinateToEuclidean (s.position v)
  let c:=fun i=>X z+T i (q i)
  have expr(i:ℕ)(v:s.carrier): Z i v=T i v-T i (q i):=by dsimp only [Z,T,centeredCurvatureDilation];rw [map_smul,map_sub,smul_sub]
  have d(i:ℕ)(v:s.carrier):dist (T i v) (c i)=dist (Z i v) (X z):=by
    rw [expr,dist_eq_norm,dist_eq_norm];congr 1;dsimp only [c];abel
  have cb(i:ℕ)(v:s.carrier):surfaceCurvatureScale (fun p=>b i • s.position p) v=surfaceCurvatureScale (Y i) v:=by
    have e:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 v
    simp only [sub_zero] at e
    rw [e,centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) v (bp i)]
  have rc:∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (T i v) (c i)<R → surfaceCurvatureScale (fun p=>b i • s.position p) v≤B:=by
    obtain ⟨R,rp,B,cap⟩:=track.curvature z iz
    exact ⟨R,rp,B,cap.mono fun i bd v inn=>cb i v ▸ bd v (d i v ▸ inn)⟩
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨B,D,bp',dp,dB,disks⟩:=local_curvature_in_windows_with_moving_centers_gives_uniform_tangent_disks s bp c rc N nc unit orth
  obtain ⟨r,rp,single⟩:=track.a_negative_compact_test_on_a_canonical_cover_forces_an_eventually_single_low_original_normal_fiber_at_every_mark finer bp domain geom trial z iz
  have sm:ContDiffAt ℝ ∞ F z:=(analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt ((geom z iz).1 j)).contDiffAt
  obtain ⟨σ,sp,angles⟩:=track.original_normals_near_a_smooth_parameter_approach_its_own_unoriented_normal finer bp normal iz sm (geom z iz).2.2 (1/4) (by norm_num)
  let ρ:=min (D/64) (min (r/8) σ)
  have he:0<ρ:=lt_min (by positivity) (lt_min (by positivity) sp)
  have hD:ρ≤D/64:=min_le_left _ _
  have hr:ρ≤r/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hσ:ρ≤σ:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,B,D,he,by linarith,?_⟩
  filter_upwards [disks,single,angles] with i disk one angle
  let W:=T i ⁻¹' ball (c i) (4*ρ)
  have meet(v:s.carrier)(near:dist (Z i v) (X z)<ρ):∃p∈connectedComponentIn W v,∃t:ℝ,|t|<r ∧ Z i p=X z+t • n:=by
    have near':dist (T i v) (c i)<ρ:=d i v ▸ near
    obtain ⟨G⟩:=disk v (near'.trans_le (by linarith))
    have sign:∃a:ℝ,(a=1 ∨ a= -1) ∧ ‖n-a • N v‖≤1/4:=by
      rcases min_lt_iff.mp (angle v (near.trans_le hσ)) with pos|neg
      · exact ⟨1,Or.inl rfl,by simpa only [one_smul,norm_sub_rev n (N v)] using pos.le⟩
      · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_smul,sub_neg_eq_add,add_comm n (N v)] using neg.le⟩
    obtain ⟨k,kw,t,hs,eq⟩:=tangent_graph_component_meets_fixed_normal_line (bp i) G (unit v) bp' dB (euclideanUnitChartNormal_unit (geom z iz).2.2) sign orth he (by linarith) near'
    change T i k=c i+t • n at eq
    exact ⟨k,kw,t,hs.trans_le (by linarith),by rw [expr,eq];dsimp only [c];abel⟩
  intro p pn
  have pc:dist (T i p) (c i)<ρ:=d i p ▸ pn
  obtain ⟨G⟩:=disk p (pc.trans_le (by linarith))
  refine ⟨G,?_⟩
  intro v vn
  obtain ⟨p₁,h₁,t₁,s₁,e₁⟩:=meet p pn
  obtain ⟨p₂,h₂,t₂,s₂,e₂⟩:=meet v vn
  have same:t₁=t₂:=one t₁ t₂ s₁ s₂ ⟨p₁,e₁⟩ ⟨p₂,e₂⟩
  have inj:Injective (Z i):=surfaceCartesianEquiv.symm.injective.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).injective
  have eqp:p₁=p₂:=inj (e₁.trans ((same ▸ e₂).symm))
  have eqC:connectedComponentIn W v=connectedComponentIn W p:=(connectedComponentIn_eq h₂).trans ((connectedComponentIn_eq (eqp ▸ h₁)).symm)
  have inV:v∈connectedComponentIn W p:=eqC ▸ mem_connectedComponentIn (show v∈W from mem_ball.mpr ((d i v ▸ vn).trans_le (by linarith)))
  have trap:=raw_tangent_disk_traps_connected_component (bp i) G (unit p) (show 0<2*ρ by positivity) (show 4*(2*ρ)<D by linarith) (pc.trans_le (by linarith))
  change connectedComponentIn ((T i) ⁻¹' ball (c i) (2*(2*ρ))) p⊆_ at trap
  rw [show 2*(2*ρ)=4*ρ by ring] at trap
  obtain ⟨m,im,rfl⟩:=trap inV
  exact ⟨normalReferencePlaneCoordinates (unit p) m,(normalReferencePlaneCoordinates_ball (unit p)).mpr ((closedBall_subset_ball (show 4*(2*ρ)<D/2 by linarith)) im),rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.a_negative_canonical_cover_has_one_true_original_tangent_graph_containing_every_material_point_of_a_fixed_ball_at_each_mark
