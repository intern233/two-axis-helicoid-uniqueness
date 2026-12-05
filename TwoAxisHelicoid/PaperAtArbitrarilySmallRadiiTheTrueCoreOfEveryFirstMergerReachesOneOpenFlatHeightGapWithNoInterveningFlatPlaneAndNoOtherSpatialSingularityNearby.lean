import TwoAxisHelicoid.PaperTheOriginIsAGenuinelyIsolatedSpatialCurvatureSingularityOfEveryFirstMergerAndAllOfItsOtherSingularitiesFormOneClosedGlobalLipschitzHeightGraph
import TwoAxisHelicoid.PaperAtEveryPhysicalRadiusTheDistinguishedCoreComponentOfAnUnmarkedRawBlowdownHasAnOffPlaneLimitUnlessItsOwnAnnulusContainsAGenuineCentralSingularity
import TwoAxisHelicoid.PaperARegularAffineDiskOfOneActualFlatLevelPreventsTheFixedCoreComponentFromCrossingThatLevelInItsOwnPrescribedPhysicalBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- In arbitrarily small physical balls around the isolated singular origin,
the actual fixed-core component attains a nonzero limiting height. A regular
disk at any intervening flat height would block this component. -/
theorem in_every_small_neighborhood_of_the_spatially_isolated_origin_of_a_genuine_first_merger_the_true_core_reaches_a_one_sided_gap_abutting_its_central_plane
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){η:ℝ}(ep:0<η):
    let Y:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃R>0,R<η ∧ (∀v∈D.P,‖v‖≤2*R→v=0) ∧
      ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃x∈D.L\D.P,‖x‖≤R ∧ 0< inner ℝ x n ∧
        (∀c:ℝ,0<c→c< inner ℝ x n→¬IsFlatBlowdownPlane D.atlas n c) ∧
        ∃p:ℕ→s.carrier,(∀ᶠ i in (D.l:Filter ℕ),p i∈connectedComponentIn ((Y i) ⁻¹' ball 0 R) core) ∧
          Tendsto (fun i=>Y i (p i)) (D.l:Filter ℕ) (𝓝 x) := by
  intro Y
  obtain ⟨_,_,_,_,C,cp,_,bound,_,_,_,_⟩:=the_origin_is_an_isolated_spatial_curvature_singularity_of_every_genuine_first_merger_and_all_remaining_singular_points_form_one_closed_global_lipschitz_graph D flat
  let d:=1/(1+C)
  have dp:0<d:=by dsimp only [d];positivity
  let t:=min η d/16
  have tp:0<t:=div_pos (lt_min ep dp) (by norm_num)
  have size:16*t=min η d:=by dsimp only [t];ring
  have tr:4*t<η:=by linarith only [size,min_le_left η d,tp]
  have td:8*t<d:=by linarith only [size,min_le_right η d,tp]
  have clear(v:E3)(vs:v∈D.P)(vb:‖v‖≤2*(4*t)):v=0:=by
    by_contra nz
    have far:d≤‖v‖:=bound _ ⟨vs,nz⟩
    linarith only [far,vb,td]
  obtain ⟨x,xl,xb,p,inV,cv,sign⟩:=at_each_prescribed_radius_the_same_core_component_of_an_unmarked_blowdown_has_an_off_plane_limit_unless_its_equatorial_annulus_contains_a_singularity s core D.finer D.marks.shrinks D.atlas D.regular D.hits D.outside flat tp
  have off:inner ℝ x m≠0:=by
    apply sign.resolve_right
    rintro ⟨xs,big,small⟩
    have z:=clear x xs (by linarith only [small,tp])
    rw [z,norm_zero] at big
    linarith only [big,tp]
  have xr:x∈D.L\D.P:=⟨xl,fun xs=>off (by rw [clear x xs (by linarith only [xb,tp]),inner_zero_left])⟩
  refine ⟨4*t,by positivity,tr,clear,?_⟩
  have provide(n:E3)(cn:IsFlatBlowdownPlane D.atlas n 0)(pos:0< inner ℝ x n):
      (∀c:ℝ,0<c→c< inner ℝ x n→¬IsFlatBlowdownPlane D.atlas n c):=by
    intro c hc before ff
    have clean(z:ℂ)(short:‖z‖≤4*t):c • n+concentrationPlaneInclusion ff.1 z∉D.P:=by
      let J:=concentrationPlaneInclusion ff.1
      have projNorm:‖J z‖=‖z‖:=(concentrationPlaneProjection_properties ff.1).2.2.2 _
      have height:inner ℝ (c • n+J z) n=c:=by
        have perp:inner ℝ (J z) n=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates ff.1 z).property
        rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,cn.1,one_pow,mul_one,perp,add_zero]
      have xt:inner ℝ x n≤4*t:=by
        have h:=real_inner_le_norm x n
        rw [cn.1,mul_one] at h
        exact h.trans xb
      have boundNorm:‖c • n+J z‖≤2*(4*t):=by
        have tri:=norm_add_le (c • n) (J z)
        rw [norm_smul,Real.norm_of_nonneg hc.le,cn.1,mul_one,projNorm] at tri
        linarith only [tri,before,xt,short]
      intro sy
      have zero:=clear _ sy boundNorm
      change c • n+J z=0 at zero
      rw [zero,inner_zero_left] at height
      exact hc.ne' height.symm
    let δ:=(inner ℝ x n-c)/2
    have dp':0<δ:=half_pos (sub_pos.mpr before)
    have cap:=a_regular_affine_disk_in_one_flat_plane_prevents_the_original_core_component_in_its_projection_ball_from_crossing_that_height D ff hc (by positivity : 0<4*t) clean dp'
    have limit: Tendsto (fun i=>inner ℝ (Y i (p i)) n) (D.l:Filter ℕ) (𝓝 (inner ℝ x n)):=cv.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=n))
    have eventuallyLow:∀ᶠ i in (D.l:Filter ℕ),inner ℝ (Y i (p i)) n≤c+δ:=by
      filter_upwards [cap,inV] with i row pin
      exact (row (p i) pin).le
    have bd:=le_of_tendsto limit eventuallyLow
    dsimp only [δ] at bd
    linarith only [bd,before]
  rcases lt_or_gt_of_ne off with neg|pos
  · have cn:IsFlatBlowdownPlane D.atlas (-m) 0:=by simpa only [neg_zero] using flat_plane_neg_normal D.atlas flat
    have hh:0< inner ℝ x (-m):=by rw [inner_neg_right];linarith only [neg]
    exact ⟨-m,Or.inr rfl,cn,x,xr,xb,hh,provide (-m) cn hh,p,inV,cv⟩
  · exact ⟨m,Or.inl rfl,flat,x,xr,xb,pos,provide m flat pos,p,inV,cv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_every_small_neighborhood_of_the_spatially_isolated_origin_of_a_genuine_first_merger_the_true_core_reaches_a_one_sided_gap_abutting_its_central_plane
