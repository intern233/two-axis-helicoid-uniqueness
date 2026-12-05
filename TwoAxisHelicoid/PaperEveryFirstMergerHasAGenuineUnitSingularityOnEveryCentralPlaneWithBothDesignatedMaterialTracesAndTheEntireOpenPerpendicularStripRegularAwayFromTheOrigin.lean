import TwoAxisHelicoid.PaperTheCentralSingularitiesOfAnyFirstMergerWithAClosestUnitContactAreConfinedToTheTwoExteriorRaysOfOneActualDiameterAndAvoidTheWholePerpendicularOpenStrip
import TwoAxisHelicoid.PaperBothTheCoreAndTheSameInitiallyDetachedFirstMergerComponentCoverEveryRegularPointOfTheWholeOpenCentralUnitDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- At the exact physical merger radius, a genuine central singularity is shared by
the distinguished core trace and the trace of the designated formerly detached seed.
Every other nonzero central singularity lies on the opposite ray outside the disk. -/
theorem each_central_plane_of_a_genuine_first_merger_has_a_singular_unit_contact_of_both_designated_material_traces_and_an_entire_perpendicular_open_strip_free_of_other_singularities
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0):
    (∀x:E3,x≠0→inner ℝ x m=0→‖x‖≤1→x∈D.coreTrace 1 ∧ x∈D.seedTrace 1) ∧
    (∀x∈D.P,x≠0→inner ℝ x m=0→1≤‖x‖) ∧
    ∃w∈D.P,inner ℝ w m=0 ∧ ‖w‖=1 ∧ w∈D.coreTrace 1 ∧ w∈D.seedTrace 1 ∧
      (∀x∈D.P,inner ℝ x m=0→x=0 ∨ x=w ∨ ∃t:ℝ,1≤t ∧ x=(-t) • w) ∧
      (∀x:E3,x≠0→inner ℝ x m=0→|inner ℝ x w|<1→x∉D.P) := by
  have cover:=the_core_and_the_designated_seed_component_both_accumulate_on_every_regular_point_of_the_entire_open_central_unit_disk_of_a_first_merger D flat
  obtain ⟨all,bound,w,ws,wl,wu,wc,_⟩:=if_every_regular_interior_central_point_is_in_both_first_merger_traces_then_the_same_unit_circle_contains_a_genuine_singularity_and_the_punctured_interior_is_regular D flat (by
    intro y yl yr yo
    obtain ⟨c,e⟩:=cover y yl yr yo
    exact ⟨c,D.seed_trace_in_detached_trace_below_threshold le_rfl e⟩)
  have whole(x:E3)(nz:x≠0)(level:inner ℝ x m=0)(short:‖x‖≤1):x∈D.coreTrace 1 ∧ x∈D.seedTrace 1:=by
    refine ⟨(all _ nz level short).1,?_⟩
    let f:ℝ→E3:=fun t=>t • x
    have f1:f 1=x:=one_smul _ _
    have lim:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 x):=by
      rw [←f1]
      exact ((continuous_id.smul continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have closed:IsClosed (D.seedTrace 1):=materialSetTrace_closed _ _
    apply closed.mem_of_tendsto lim
    have pos:∀ᶠ t:ℝ in 𝓝[<] 1,0<t:=mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
    have lt:∀ᶠ t:ℝ in 𝓝[<] 1,t<1:=self_mem_nhdsWithin
    filter_upwards [pos,lt] with t tp tl
    have lev:inner ℝ (f t) m=0:=by simp only [f,real_inner_smul_left,level,mul_zero]
    have small:‖f t‖<1:=by
      change ‖t • x‖<1
      rw [norm_smul,Real.norm_of_nonneg tp.le]
      exact ((mul_lt_mul_of_pos_right tl (norm_pos_iff.mpr nz)).trans_eq (one_mul _)).trans_le short
    exact (cover _ lev small (fun h=>small.not_ge (bound _ h (smul_ne_zero tp.ne' nz) lev))).2
  have wn:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  exact ⟨whole,bound,w,ws,wl,wu,wc,(whole _ wn wl wu.le).2,a_unit_central_singularity_of_minimum_radius_in_a_genuine_first_merger_forces_every_other_nonzero_central_singularity_onto_its_opposite_exterior_ray D flat bound ws wl wu⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_central_plane_of_a_genuine_first_merger_has_a_singular_unit_contact_of_both_designated_material_traces_and_an_entire_perpendicular_open_strip_free_of_other_singularities
