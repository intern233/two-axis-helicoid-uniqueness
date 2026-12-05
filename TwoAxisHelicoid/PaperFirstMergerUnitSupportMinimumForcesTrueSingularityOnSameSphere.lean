import TwoAxisHelicoid.PaperFlatRegularSupportExcludesNearbySingleMinimaOfFirstMergerComponent
import TwoAxisHelicoid.PaperBoundaryOfOpenFamilyOfTopLevelSupportMinima
import TwoAxisHelicoid.PaperDoubleNormalConstantOnLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology RealInnerProductSpace

/-- A support-radius minimum at the real first reconnection forces a genuine
curvature singularity on the same unit sphere, still in its core component.
All regular alternatives, including double plane leaves, are excluded. -/
theorem FirstMergerRawBlowdown.a_support_minimum_forces_a_true_unit_singularity
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    let K:=connectedComponentIn (closedBall (0:E3) 1∩D.L) 0
    let ρ:=fun x:E3=>‖x‖^2
    IsLocalMinOn ρ D.L D.x→∃y∈K,‖y‖=1 ∧ y∈D.P:=by
  intro K ρ minx
  by_cases singular:D.x∈D.P
  · exact ⟨D.x,D.attachment_connected_to_origin_within_critical_ball,D.xunit,singular⟩
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let A:=fun y:E3=>HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a D.l D.P D.L y
  let P:=fun y:E3=>y∉D.P ∧ ¬A y
  have sub:K⊆(closedBall (0:E3) 1∩D.L):=connectedComponentIn_subset _ _
  have ok:(0:E3)∈K:=mem_connectedComponentIn ⟨mem_closedBall_self zero_le_one,D.inside D.origin⟩
  have openSingle:∀y∈K,P y→∀ᶠ z in 𝓝 y,z∈K→P z:=by
    rintro y yk ⟨off,single⟩
    have reg:y∈D.L\D.P:=⟨(sub yk).2,off⟩
    have avoid:y∉closure (D.L\D.atlas.leaf y):=fun h=>single
      (accumulating_leaves_force_actual_double_normal_sheets D.finer D.atlas reg (D.regular y off) D.hits _ nc un orth h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds avoid] with z valid zk
    have same:z∈D.atlas.leaf y:=by
      by_contra bad
      exact valid (subset_closure (show z∈D.L\D.atlas.leaf y from ⟨(sub zk).2,bad⟩))
    exact ⟨(D.atlas.leaf_subset_regular reg same).2,fun hz=>single
      ((D.atlas.double_sheet_equiv_throughout_actual_leaf nc un orth D.finer D.regular D.hits D.outside same).mpr hz)⟩
  have initial:P D.x:=⟨singular,D.regular_neck_is_a_single_sheet singular normal⟩
  have bound:∀z∈K,ρ z≤1:=by
    intro z zv
    have small:=mem_closedBall_zero_iff.mp (sub zv).1
    change ‖z‖^2≤1
    nlinarith [norm_nonneg z]
  obtain ⟨y,yk,ye,non,near⟩:=connected_sublevel_carries_a_boundary_point_of_an_open_family_of_top_minima
    (K:=K) (f:=ρ) isPreconnected_connectedComponentIn (fun z zk=>(sub zk).2) (continuous_norm.pow 2) bound
    openSingle D.attachment_connected_to_origin_within_critical_ball initial (by simp [ρ,D.xunit]) minx ok (by norm_num [ρ])
  have yu:‖y‖=1:=by change ‖y‖^2=1 at ye;nlinarith [norm_nonneg y]
  refine ⟨y,yk,yu,?_⟩
  by_contra off
  have yr:y∈D.L\D.P:=⟨(sub yk).2,off⟩
  by_cases dbl:A y
  · let q:IntrinsicBlowdownLeaf D.atlas y:=⟨y,D.atlas.mem_leaf_self y⟩
    obtain ⟨m,mu,all⟩:=raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set nc un orth a D.marks.shrinks D.finer
      D.atlas D.singular D.regular D.hits D.outside y yr q dbl
    have data:=all y yr q dbl
    have flat:=D.atlas.physical_full_plane_is_flat D.lClosed yr mu data.1 data.2.1
    have exclude:=D.flat_regular_leaf_excludes_nearby_single_unit_component_minima normal yr mu (flat.2.2.2 y yr (real_inner_comm _ _))
    obtain ⟨v,⟨vk,level,⟨regular,single⟩,m⟩,avoid⟩:=((mem_closure_iff_frequently.mp near).and_eventually exclude).exists
    have u:‖v‖=1:=by change ‖v‖^2=1 at level;nlinarith [norm_nonneg v]
    exact avoid vk regular u single m
  · have notmin:¬IsLocalMinOn ρ D.L y:=fun h=>non ⟨⟨off,dbl⟩,h⟩
    have exclude:=D.single_regular_point_separates_same_radius_support_minima yr normal dbl notmin
    obtain ⟨v,⟨vk,level,_,m⟩,avoid⟩:=((mem_closure_iff_frequently.mp near).and_eventually exclude).exists
    exact avoid (sub vk).2 (level.trans ye.symm) m
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.a_support_minimum_forces_a_true_unit_singularity
