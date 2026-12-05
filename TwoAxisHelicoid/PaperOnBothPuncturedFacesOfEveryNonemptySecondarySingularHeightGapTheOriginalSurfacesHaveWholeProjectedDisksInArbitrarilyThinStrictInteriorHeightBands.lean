import TwoAxisHelicoid.PaperEveryNearFaceStrictSlabLimitDiskWithUniformSpatialChordsGeneratesTrueProjectedOriginalMaterialSectionsEntirelyInAnArbitrarilyThinStrictInteriorBand
import TwoAxisHelicoid.PaperEveryNonemptyStrictSlabBetweenAdjacentSecondarySingularHeightsAccumulatesOnBothOfItsEntirePuncturedFacesIndependently
import TwoAxisHelicoid.PaperEveryGenuineSecondarySingularPlaneGivesAUniformOneSidedCurvatureEstimateForAllOriginalSheetsInTheFullConeExteriorToItsUniquePuncture
import TwoAxisHelicoid.PaperInEachExactAffineSliceOfTheSecondarySpatialSupportTheComponentContainingAnyMarkCanReachEveryRadiusWithoutPassingAnyNonincidentSingularHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold unitInterval

/-- Every regular point on either face of a nonempty gap supports true
original projected disks arbitrarily close in height to that face. The
projection radius is fixed before the height tolerance and each disk
stays a positive distance from both faces, uniformly in the original
index and across its entire parameter disk. -/
theorem both_faces_of_a_nonempty_secondary_singular_height_gap_have_whole_original_projected_disks_in_arbitrarily_thin_strict_interior_bands_uniformly_separated_from_both_faces
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
      let K:={x:E3|x∈L ∧ H x∈Ioo (H lo) (H hi)}
      (∀z∈S,H z∉Ioo (H lo) (H hi)) → K.Nonempty →
      ∀v:E3,v=lo ∨ v=hi → ∀y:E3,H y=H v → y≠v → ∃ρ>0,∀ε>0,∃a₀>0,∀ᶠ i in (D.l:Filter ℕ),
        ∃g:ℂ→s.carrier,ContinuousOn g (ball (P y) ρ) ∧ ∀z∈ball (P y) ρ,
          P (Z i (g z))=z ∧ H (Z i (g z))∈Ioo (H lo+a₀) (H hi-a₀) ∧ |H (Z i (g z))-H v|<ε := by
  intro o b Y Z S H P L here lo low hi high K gap ne v face y yh yne
  have contact:=every_nonempty_open_slab_between_adjacent_secondary_singular_heights_accumulates_on_each_entire_punctured_face_independently
    D nz wh flat normal p tp tz here lo low hi high gap ne v face y yh yne
  have vs:v∈S:=face.elim (fun eq=>eq ▸ low) (fun eq=>eq ▸ high)
  have planes:H v=H lo ∨ H v=H hi:=face.imp (congrArg H) (congrArg H)
  have py:P v≠P y:=by
    intro eq
    exact yne (plane_projection_and_height_separate_points flat.1 eq.symm (by rw [real_inner_comm n y,real_inner_comm n v];exact yh))
  let r:=dist (P v) (P y)/16
  have rp:0<r:=div_pos (dist_pos.mpr py) (by norm_num)
  have far:8*r<dist (P v) (P y):=by dsimp only [r];linarith only [dist_pos.mpr py]
  obtain ⟨e,ep,e1,cones⟩:=every_true_secondary_singular_plane_controls_all_sheet_curvature_in_a_uniform_cone_exterior_to_its_unique_puncture
    D nz wh flat normal p tp tz here
  obtain ⟨δ,δp,δr,patches⟩:=a_curvature_window_at_changing_material_centers_has_one_uniform_analytic_disk_whose_physical_chord_bounds_are_proportional_to_the_prescribed_length
  let f:=e*r/16
  have fp:0<f:=by dsimp only [f];positivity
  have fr:f≤r:=by dsimp only [f];linarith only [mul_le_mul_of_nonneg_right e1 rp.le,rp]
  let m:=f/4
  let d:=δ/4
  let ρ:=m*d/32
  have mp:0 < m:=div_pos fp (by norm_num)
  have dd:0<d:=div_pos δp (by norm_num)
  have ρp:0<ρ:=by dsimp only [ρ];positivity
  have pl(a b:E3):dist (P a) (P b)≤dist a b:=by rw [dist_eq_norm,dist_eq_norm,←map_sub];exact (concentrationPlaneProjection_properties flat.1).2.2.1 _
  refine ⟨ρ,ρp,?_⟩
  intro η ηp
  let τ:=min ρ (min f (min (m*(1/4096)/256) (η/16)))
  have τp:0<τ:=lt_min ρp (lt_min fp (lt_min (by positivity) (by positivity)))
  have τr:τ≤ρ:=min_le_left _ _
  have τf:τ≤f:=(min_le_right _ _).trans (min_le_left _ _)
  have τm:τ ≤ m*(1/4096)/256:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have τη:τ≤η/16:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨x,xK,yx⟩:=Metric.mem_closure_iff.mp contact τ τp
  have xy:dist x y<τ:=by rwa [dist_comm]
  have base:|H x-H v|<τ:=by
    rw [←yh]
    change |inner ℝ n x-inner ℝ n y|<τ
    rw [←inner_sub_right]
    exact ((abs_real_inner_le_norm n (x-y)).trans_eq (by rw [flat.1,one_mul,dist_eq_norm])).trans_lt xy
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  have cl(i:ℕ):IsClosed (range (Z i)):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (bp i)) |>.isClosed_range
  obtain ⟨q,hit⟩:=a_material_trace_of_nonempty_closed_images_selects_a_marked_sequence_at_every_one_of_its_points D.l Z p cl xK.1
  obtain ⟨Q,qr,at0,chord⟩:=patches s D.l p q b fp hit (by
    filter_upwards [cones v vs y yh r rp far,Metric.tendsto_nhds.mp hit f fp] with i cur mark
    refine ⟨bp i,?_⟩
    intro u near
    have tri:=dist_triangle (Z i u) (Z i (q i)) x
    have close:dist (Z i u) y<e*r:=(dist_triangle _ _ _).trans_lt (by
      have er:e*r=16*f:=by dsimp only [f];ring
      linarith only [tri,mark,xy,τf,near,er,fp])
    exact (cur u close).trans (by rw [one_div,one_div];exact inv_anti₀ fp fr))
  let F:=fun u=>coordinateToEuclidean (Q.position u)
  have q0:F 0=x:=at0
  have all:=every_centered_material_disk_whose_center_is_strictly_between_two_true_secondary_singular_levels_stays_strictly_between_them_on_its_entire_domain
    D nz wh flat normal p tp tz here lo low hi high Q (by change H (F 0)∈Ioo (H lo) (H hi);rw [q0];exact xK.2)
  have dc:d≤δ:=by dsimp only [d];linarith
  have dR:d≤Q.radius/4:=by rw [qr];dsimp only [d];linarith
  have near:64*|H (F 0)-H v|/Q.radius ≤ m/2:=by rw [qr,q0];linarith only [τm,base,mp]
  have fit:8*|H (F 0)-H v|<η:=by rw [q0];linarith only [base,τη,ηp]
  obtain ⟨a₀,ap,graphs⟩:=Q.near_either_face_of_a_strict_slab_its_own_original_projected_material_sections_remain_entirely_inside_the_prescribed_thin_open_band
    bp flat.1 planes dd dR mp all (by
      intro u hu v hv
      have bound:=(chord u (closedBall_subset_closedBall dc hu) v (closedBall_subset_closedBall dc hv)).1
      change m*dist u v≤dist (F u) (F v)
      dsimp only [m];linarith only [bound]) near fit
  refine ⟨a₀,ap,?_⟩
  have atzero:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
  have centre:Tendsto (fun i=>P (Z i (Q.parameter i 0))) (D.l:Filter ℕ) (𝓝 (P x)):=by
    rw [←q0]
    exact (P.continuous.comp coordinateToEuclidean.continuous).continuousAt.tendsto.comp (Q.values.tendsto_at atzero)
  filter_upwards [graphs,Metric.tendsto_nhds.mp centre ρ ρp] with i ⟨g,cg,_,law⟩ close
  have room:ball (P y) ρ⊆ball (P (Z i (Q.parameter i 0))) (((m/2)/2)*d):=by
    intro z nearz
    have tr1:=dist_triangle z (P y) (P x)
    have tr2:=dist_triangle z (P x) (P (Z i (Q.parameter i 0)))
    rw [dist_comm (P x) (P (Z i (Q.parameter i 0)))] at tr2
    apply mem_ball.mpr
    have step:=pl y x
    dsimp only [ρ] at τr close nearz
    linarith only [tr1,tr2,mem_ball.mp nearz,step,yx,τr,close,mul_pos mp dd]
  exact ⟨g,cg.mono room,fun z hz=>law z (room hz)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_faces_of_a_nonempty_secondary_singular_height_gap_have_whole_original_projected_disks_in_arbitrarily_thin_strict_interior_bands_uniformly_separated_from_both_faces
