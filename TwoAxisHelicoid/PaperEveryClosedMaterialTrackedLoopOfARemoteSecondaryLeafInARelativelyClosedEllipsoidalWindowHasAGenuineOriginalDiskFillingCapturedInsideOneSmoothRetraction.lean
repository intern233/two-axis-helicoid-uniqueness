import TwoAxisHelicoid.PaperEveryCompactRelativelyClosedSingleSecondaryLeafWindowAdmitsASmoothRetractionCapturingEntireConnectedPiecesOfTheActualRecenteredOriginalSurfaces
import TwoAxisHelicoid.PaperEveryPhysicalEllipsoidInEveryRemoteMaterialCenteredSecondaryZoomOfTheOriginalPuncturedTorusHasOnlyGenuineOriginalOpenDiskComponents
import TwoAxisHelicoid.PaperSingleLeafOriginalEllipsoidFilling
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Tracked loops in a regular compact window of a genuine remote secondary
zoom are captured in a topological disk on the original punctured torus. -/
theorem SecondaryBlowdownAtlas.a_closed_material_tracked_secondary_loop_in_a_relatively_closed_ellipsoid_has_a_genuine_original_disk_inside_one_retaining_retraction
    {s:PaperSurface}{centers:ℕ→s.carrier}{a t:ℕ→ℝ}{l:Ultrafilter ℕ}{S:Set E3}
    (A:SecondaryBlowdownAtlas s centers (fun i=>a i/t i) l S (secondaryMaterialTrace s centers (fun i=>a i/t i) l))
    {x:E3}(reg:x∈secondaryMaterialTrace s centers (fun i=>a i/t i) l\S)
    (emb:letI:=A.intrinsicLeafTopology reg;IsEmbedding (IntrinsicSecondaryLeaf.position (A:=A) (x:=x)))
    (nearLeaf:∀y∈A.leaf x,A.leaf x∈𝓝[secondaryMaterialTrace s centers (fun i=>a i/t i) l] y)
    (ap:∀i,0<a i)(tp:∀i,0<t i)(az:Tendsto a (l:Filter ℕ) (𝓝 0))(tz:Tendsto t (l:Filter ℕ) (𝓝 0))
    {w:E3}(nz:w≠0)(ow:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (centers i))) (l:Filter ℕ) (𝓝 w))
    (tracks:∀γ:C(unitInterval,E3),γ 0=γ 1 → (∀u,γ u∈A.leaf x) → ∀ε>0,
      ∀ᶠ i in (l:Filter ℕ),∃α:C(unitInterval,s.carrier),α 0=α 1 ∧
        ∀u,dist (coordinateToEuclidean (centeredCurvatureDilation s.position (centers i) (a i/t i) (α u))) (γ u)<ε)
    (γ : C(unitInterval,E3)) (closed : γ 0 = γ 1) (leaf : ∀ t, γ t ∈ A.leaf x)
    (T : E3 ≃L[ℝ] E3) (c : E3) (R : ℝ)
    (loopBall : range γ ⊆ T ⁻¹' ball c R)
    (closedHere : ∀ y ∈ closure (A.leaf x), T y ∈ closedBall c R → y ∈ A.leaf x) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    let X := IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
    ∃ (r : E3 → IntrinsicSecondaryLeaf A x) (O : Set E3) (δ : ℝ),
      0 < δ ∧ IsOpen O ∧ ContinuousOn r O ∧ (∀ q, X q ∈ O → r (X q) = q) ∧
      (∀ t, ball (γ t) δ ⊆ O) ∧
      ∀ᶠ j in (l : Filter ℕ), ∃ (D : Set s.carrier) (_ : D ≃ₜ complexUnitDisk)
        (α : C(unitInterval,D)), α 0 = α 1 ∧
        (∀ q ∈ D, coordinateToEuclidean (centeredCurvatureDilation s.position (centers j) (a j/t j) q) ∈ O) ∧
        ∀ u, dist (coordinateToEuclidean (centeredCurvatureDilation s.position (centers j) (a j/t j) (α u))) (γ u) < δ := by
  let := A.intrinsicLeafTopology reg
  let := A.intrinsicLeafChartedSpace reg
  let scaled (j : ℕ) (q : s.carrier) : E3 := coordinateToEuclidean (centeredCurvatureDilation s.position (centers j) (a j/t j) q)
  have cont (j : ℕ) : Continuous (scaled j) := by
    dsimp only [scaled,centeredCurvatureDilation]
    have d:Continuous (fun p:s.carrier=>s.position p-s.position (centers j)):=s.closedEmbedding.continuous.sub continuous_const
    exact coordinateToEuclidean.continuous.comp ((continuous_const (y:=a j/t j)).smul d)
  have compactLoop : IsCompact (range γ) := isCompact_range γ.continuous
  let B := T ⁻¹' ball c R
  let K := T ⁻¹' closedBall c R
  have bk : B ⊆ K := preimage_mono ball_subset_closedBall
  have komp : IsCompact K := T.toHomeomorph.isProperMap.isCompact_preimage (isCompact_closedBall c R)
  have op : IsOpen B := isOpen_ball.preimage T.continuous
  obtain ⟨r,O,U,Oopen,Uopen,near,contained,rcont,fix,capture⟩ :=
    A.compact_relatively_closed_windows_of_a_spatially_open_embedded_secondary_leaf_retract_all_nearby_connected_compactly_confined_genuine_material reg emb nearLeaf K komp (fun y hy => closedHere y hy.2 hy.1)
  have inside : range γ ⊆ B ∩ U := by
    rintro _ ⟨t,rfl⟩
    have h := loopBall (mem_range_self t)
    exact ⟨h,near ⟨bk h,leaf t⟩⟩
  obtain ⟨δ,dp,thick⟩ := compactLoop.exists_thickening_subset_open (op.inter Uopen) inside
  have around (t : unitInterval) : ball (γ t) δ ⊆ B ∩ U := by
    intro y hy
    apply thick
    exact mem_thickening_iff.mpr ⟨γ t,mem_range_self t,hy⟩
  refine ⟨r,O,δ,dp,Oopen,rcont.continuousOn,fix,fun t y hy => contained ((around t hy).2),?_⟩
  have disks:=all_ellipsoid_components_on_a_shrinking_secondary_zoom_outside_the_original_topological_core_are_true_open_disks s T ap tp az tz nz ow c R
  have align (j:ℕ)(p:s.carrier):T (scaled j p)=(t j)⁻¹ • (a j • (T ∘ coordinateToEuclidean ∘ s.position) p - T (a j • coordinateToEuclidean (s.position (centers j)))):=by
    simp only [scaled,centeredCurvatureDilation,map_smul,map_sub,smul_sub,smul_smul,Function.comp_apply,div_eq_inv_mul]
  filter_upwards [tracks γ closed leaf δ dp,disks,capture] with j track disk cap
  obtain ⟨α,hα,closeα⟩ := track
  let D := connectedComponentIn (scaled j ⁻¹' B) (α 0)
  have inBU (t : unitInterval) : scaled j (α t) ∈ B ∩ U := around t (closeα t)
  have inD : range α ⊆ D :=
    (isPreconnected_range α.continuous).subset_connectedComponentIn (mem_range_self 0)
      (by rintro _ ⟨t,rfl⟩; exact (inBU t).1)
  let H := scaled j '' D
  have hconn : IsPreconnected H := isPreconnected_connectedComponentIn.image _ (cont j).continuousOn
  have within : H ⊆ K := by
    rintro _ ⟨q,hq,rfl⟩
    exact bk (connectedComponentIn_subset (scaled j ⁻¹' B) (α 0) hq)
  have allD := cap H hconn within (image_subset_range _ _) ⟨_, ⟨_,inD (mem_range_self 0),rfl⟩,(inBU 0).2⟩
  let lift : C(unitInterval,D) := ⟨fun t => ⟨α t,inD (mem_range_self t)⟩,α.continuous.subtype_mk _⟩
  let B':=(fun p:s.carrier=>(t j)⁻¹ • (a j • (T ∘ coordinateToEuclidean ∘ s.position) p - T (a j • coordinateToEuclidean (s.position (centers j))))) ⁻¹' ball c R
  have eqSet:scaled j ⁻¹' B=B':=Set.ext (fun p=>by change T (scaled j p)∈ball c R↔_;rw [align];rfl)
  have pin:α 0∈B':=eqSet ▸ (show α 0∈scaled j ⁻¹' B from (inBU 0).1)
  obtain ⟨homeo⟩:=disk (α 0) pin
  have dD:D=connectedComponentIn B' (α 0):=congrArg (fun V=>connectedComponentIn V (α 0)) eqSet
  exact ⟨D,(Homeomorph.setCongr dD).trans homeo,lift,Subtype.ext hα,fun q hq=>allD ⟨q,hq,rfl⟩,closeα⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.a_closed_material_tracked_secondary_loop_in_a_relatively_closed_ellipsoid_has_a_genuine_original_disk_inside_one_retaining_retraction
