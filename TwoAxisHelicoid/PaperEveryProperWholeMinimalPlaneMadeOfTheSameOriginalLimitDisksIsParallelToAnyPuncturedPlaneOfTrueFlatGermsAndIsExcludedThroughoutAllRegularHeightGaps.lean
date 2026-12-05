import TwoAxisHelicoid.PaperEveryTrueSecondaryLimitDiskIsOneEntireSingularHorizontalLevelOrStaysInASingleRegularHeightGapAndCrossesBothSidesOfEveryAffinePlaneThroughEachOfItsValues
import TwoAxisHelicoid.PaperAnyLowerBoundForAnAffineHeightOfTheProperPointedGeodesicPlaneForcesThatHeightToBeConstant
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- A single true planar level, even missing one point, is a barrier for
every full proper geodesic parameter plane of the same original sequence.
The spatial map and arbitrary original curvature scale are shared by all disks. -/
theorem CenteredOriginalPlaneCharts.constant_height_in_presence_of_a_single_punctured_plane_of_true_flat_germs
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(proper:IsProperMap F)(bp:∀i,0<b i)
    {n:E3}(un:‖n‖=1)(y:E3)
    (flat:∀z:E3,inner ℝ n z=inner ℝ n y → z≠y → HasCenteredOriginalFlatGerm s q b l n (inner ℝ n y) z):
    ∀u:ℂ,inner ℝ n (F u)=inner ℝ n (F 0) := by
  let h:=fun u:ℂ=>inner ℝ n (F u)
  let c:=inner ℝ n y
  let E:Set ℂ:={u:ℂ|h u=c}
  have hc:Continuous h:=continuous_const.inner proper.continuous
  have eq0(u:ℂ):F u=coordinateToEuclidean ((A.disk u).position 0):=by
    have fac:=A.factor u ⟨0,mem_ball_self (A.positive u)⟩
    rwa [A.center] at fac
  have op:IsOpen E:=by
    apply isOpen_iff_mem_nhds.mpr
    intro u eq
    have h0:inner ℝ n (coordinateToEuclidean ((A.disk u).position 0))=inner ℝ n y:=by
      rw [←eq0];exact eq
    have fill:=a_true_immersed_centered_limit_disk_meeting_a_plane_covered_by_flat_germs_away_from_one_point_is_entirely_in_that_plane bp (A.disk u) n y (mem_ball_self (A.disk u).positive) h0 flat
    apply Filter.mem_of_superset ((A.open_embedding u).isOpen_range.mem_nhds ⟨_,A.center u⟩)
    rintro v ⟨z,rfl⟩
    show inner ℝ n (F (A.parameter u z))=inner ℝ n y
    rw [A.factor]
    exact fill _ (ball_subset_ball (A.small u).le z.property)
  by_cases hit:E.Nonempty
  · have all:E=univ:=(show IsClopen E from ⟨isClosed_eq hc continuous_const,op⟩).eq_univ hit
    have at_c(u:ℂ):h u=c:=show u∈E from all.symm ▸ mem_univ u
    exact fun u=>(at_c u).trans (at_c 0).symm
  have never(u:ℂ):h u≠c:=fun eq=>hit ⟨u,eq⟩
  by_cases lower:∀u:ℂ,c≤h u
  · have bound:=A.lower_bounded_affine_height_is_constant proper n un c (fun u=>by rw [real_inner_comm n (F u)];exact lower u)
    simpa only [real_inner_comm n] using bound
  push Not at lower
  obtain ⟨v,below⟩:=lower
  have upper(u:ℂ):h u≤c:=by
    by_contra! above
    obtain ⟨r,rh⟩:=intermediate_value_univ v u hc ⟨below.le,above.le⟩
    exact never r rh
  have bound:=A.lower_bounded_affine_height_is_constant proper (-n) (by rwa [norm_neg]) (-c) (fun u=>by
    rw [inner_neg_right,neg_le_neg_iff,real_inner_comm n (F u)];exact upper u)
  intro u
  have row:=bound u
  rw [inner_neg_right,inner_neg_right,neg_inj,real_inner_comm n (F u),real_inner_comm n (F 0)] at row
  exact row

/-- At an actual intermediate concentrating zoom the height of any
such proper plane is precisely the height of a true curvature singularity. -/
theorem any_proper_whole_plane_of_actual_material_disks_in_a_concentrating_intermediate_first_merger_zoom_lies_entirely_in_one_true_singular_height
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w)→Tendsto (fun i=>t i*κ i (p i)) (D.l:Filter ℕ) atTop →
    ∀{F:ℂ→E3},CenteredOriginalPlaneCharts s p b D.l F→IsProperMap F →
    ∃z∈S,∀u:ℂ,inner ℝ n (F u)=inner ℝ n z := by
  intro o b κ S here blow F A proper
  have origin:(0:E3)∈S:=by
    intro ε ep B
    filter_upwards [blow.eventually_gt_atTop B] with i high
    exact ⟨p i,by simp only [o,sub_self,smul_zero,dist_self];exact ep,high⟩
  have height:=A.constant_height_in_presence_of_a_single_punctured_plane_of_true_flat_germs proper (fun i=>div_pos (D.marks.positive i) (tp i)) flat.1 0 (at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane D nz wh flat normal p tp tz here 0 origin)
  have germ:HasCenteredOriginalFlatGerm s p b D.l n (inner ℝ n (F 0)) (F 0):=by
    refine ⟨A.disk 0,0,mem_ball_self (A.disk 0).positive,?_,?_⟩
    · have e:=A.factor 0 ⟨0,mem_ball_self (A.positive 0)⟩
      rwa [A.center,eq_comm] at e
    · filter_upwards [ball_mem_nhds (0:ℂ) (A.positive 0)] with v hv
      have e:=A.factor 0 ⟨v,hv⟩
      exact (congrArg (fun z=>inner ℝ n z) e.symm).trans (height _)
  obtain ⟨z,zs,eq⟩:=every_genuine_planar_germ_of_any_orientation_at_an_intermediate_first_merger_zoom_has_a_true_curvature_singularity_at_its_exact_primary_normal_height D nz wh flat normal p tp tz here blow flat.1 germ
  exact ⟨z,zs,fun u=>(height u).trans eq.symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.constant_height_in_presence_of_a_single_punctured_plane_of_true_flat_germs
#print axioms TwoAxisHelicoid.Paper.any_proper_whole_plane_of_actual_material_disks_in_a_concentrating_intermediate_first_merger_zoom_lies_entirely_in_one_true_singular_height
