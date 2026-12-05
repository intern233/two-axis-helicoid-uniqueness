import TwoAxisHelicoid.PaperEveryRemoteSecondaryMagnificationSeparatesAllOriginalCompactCoresFromBoundedSpatialWindowsAndDetectsEveryCompactFrontierAtGenericPhysicalHeights
import TwoAxisHelicoid.PaperEveryDetachedCompactRegionHasConnectedLevelExits
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped RealInnerProductSpace Topology ContDiff

/-- One fixed compact spatial window accommodates arbitrary compact subregions,
every marked original sample, all unit covectors, and their exact current
heights simultaneously. The witness belongs to the same original *material*
component of the clipped level. No regularity or curvature restriction enters. -/
theorem all_exact_affine_levels_in_every_bounded_remote_secondary_window_exit_every_compact_subregion_in_their_own_clipped_original_material_component
    (s:PaperSurface){l:Filter ℕ}{p:ℕ→s.carrier}{a t:ℕ→ℝ}(ap:∀i,0<a i)(tp:∀i,0<t i)
    (az:Tendsto a l (𝓝 0))(tz:Tendsto t l (𝓝 0)){w:E3}(nz:w≠0):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (a i/t i) q)
    Tendsto o l (𝓝 w) → ∀{K:Set E3},IsCompact K →
    ∀ᶠ i in l,∀V⊆K,IsCompact V→∀(m:E3),‖m‖=1→∀q:s.carrier,Z i q∈V →
      ∃v∈connectedComponentIn ({u:s.carrier|inner ℝ m (Z i u)=inner ℝ m (Z i q)}∩(Z i) ⁻¹' V) q,Z i v∈frontier V := by
  intro o Z here K kc
  obtain ⟨C,cc,exits⟩:=every_original_compact_region_off_one_fixed_core_has_connected_level_exits s
  filter_upwards [bounded_secondary_windows_at_a_remote_primary_center_eventually_avoid_every_fixed_original_compact_core s ap tp az tz nz here cc kc] with i away
  intro V vk vc m mu q inside
  obtain ⟨O,axis⟩:=exists_isometry_with_prescribed_third_coordinate m mu
  let T:=(surfaceCartesianEquiv.symm.trans O.toContinuousLinearEquiv).trans surfaceCartesianEquiv
  let F:HelicoidSpatialFrame:=⟨T,fun u v=>by
    have orth:=O.inner_map_map (coordinateToEuclidean u) (coordinateToEuclidean v)
    change (O (coordinateToEuclidean u)).ofLp ⬝ᵥ (O (coordinateToEuclidean v)).ofLp = u ⬝ᵥ v
    simpa only [inner_eq_dot,coordinateToEuclidean_apply,WithLp.ofLp_toLp] using orth,0⟩
  let h:=fun v:s.carrier=>F.homeo (s.position v) 2
  have raw(u:s.carrier):inner ℝ m (coordinateToEuclidean (s.position u))=h u:=by
    change _=(0+T (s.position u)) 2
    rw [zero_add]
    exact (real_inner_comm (coordinateToEuclidean (s.position u)) m).trans (axis _).symm
  let g:=fun c:ℝ=>(a i/t i)*(c-h (p i))
  have bp:=div_pos (ap i) (tp i)
  have eq(u:s.carrier):inner ℝ m (Z i u)=g (h u):=by
    dsimp only [Z,centeredCurvatureDilation,g]
    rw [map_smul,map_sub,real_inner_smul_right,inner_sub_right,raw,raw]
  have pr:IsProperMap (Z i):=surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) bp).isProperMap
  obtain ⟨v,bd,conn⟩:=exits F ((Z i) ⁻¹' V) (pr.isCompact_preimage vc) (Set.disjoint_left.mpr (fun u hu=>away u (vk hu))) q inside
  refine ⟨v,connectedComponentIn_mono q ?_ conn,pr.continuous.frontier_preimage_subset V bd⟩
  intro u hu
  exact ⟨(eq u).trans ((congrArg g hu.1).trans (eq q).symm),hu.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_exact_affine_levels_in_every_bounded_remote_secondary_window_exit_every_compact_subregion_in_their_own_clipped_original_material_component
