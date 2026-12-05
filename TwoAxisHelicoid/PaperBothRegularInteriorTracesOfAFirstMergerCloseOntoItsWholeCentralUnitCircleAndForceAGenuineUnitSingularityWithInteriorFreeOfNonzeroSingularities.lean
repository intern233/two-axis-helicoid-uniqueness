import TwoAxisHelicoid.PaperEveryGenuineFirstMergerOnAnyUnmarkedPuncturedTorusHasANonzeroCurvatureSingularityInTheCentralClosedUnitDiskOfTheSameBlowdown
import TwoAxisHelicoid.PaperNoInteriorNonzeroGenuineSingularityOfAnyFirstMergerCanBelongToBothTheCoreAndTheDetachedMaterialTracesInTheSameBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Radial limits of regular points put the entire punctured closed disk in both
material traces. The connectivity estimate forbids a common nonzero singularity
in the open disk, so a central closed-disk singularity lies on its boundary. -/
theorem if_every_regular_interior_central_point_is_in_both_first_merger_traces_then_the_same_unit_circle_contains_a_genuine_singularity_and_the_punctured_interior_is_regular
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)
    (cover:∀y:E3,inner ℝ y m=0→‖y‖<1→y∉D.P→y∈D.coreTrace 1 ∧ y∈D.detachedTrace 1):
    (∀x:E3,x≠0→inner ℝ x m=0→‖x‖≤1→x∈D.coreTrace 1 ∧ x∈D.detachedTrace 1) ∧
    (∀x∈D.P,x≠0→inner ℝ x m=0→1≤‖x‖) ∧
    ∃x∈D.P,inner ℝ x m=0 ∧ ‖x‖=1 ∧ x∈D.coreTrace 1 ∧ x∈D.detachedTrace 1 := by
  obtain ⟨u,v,cap⟩:=every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat
  have closedCore:IsClosed (D.coreTrace 1):=materialSetTrace_closed _ _
  have closedDet:IsClosed (D.detachedTrace 1):=materialSetTrace_closed _ _
  have all(x:E3)(nz:x≠0)(plane:inner ℝ x m=0)(edge:‖x‖≤1):x∈D.coreTrace 1 ∧ x∈D.detachedTrace 1:=by
    let f:ℝ→E3:=fun t=>t • x
    have f1:f 1=x:=one_smul _ _
    have lim:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 x):=by
      rw [←f1]
      exact ((continuous_id.smul continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have pos:∀ᶠ t:ℝ in 𝓝[<] 1,0<t:=mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
    have lt:∀ᶠ t:ℝ in 𝓝[<] 1,t<1:=self_mem_nhdsWithin
    have smaller:∀ᶠ t:ℝ in 𝓝[<] 1,‖f t‖<‖x‖:=by
      filter_upwards [pos,lt] with t tp tl
      change ‖t • x‖<‖x‖
      rw [norm_smul,Real.norm_of_nonneg tp.le]
      exact (mul_lt_mul_of_pos_right tl (norm_pos_iff.mpr nz)).trans_eq (one_mul _)
    have avoid(y:E3):∀ᶠ t:ℝ in 𝓝[<] 1,f t≠y:=by
      by_cases eq:x=y
      · subst y;exact smaller.mono fun _ h e=>h.ne (congrArg norm e)
      · exact lim (isOpen_compl_singleton.mem_nhds eq)
    have inside:∀ᶠ t:ℝ in 𝓝[<] 1,f t∈D.coreTrace 1 ∩ D.detachedTrace 1:=by
      filter_upwards [smaller,avoid 0,avoid u,avoid v] with t small nt ut vt
      have h:inner ℝ (f t) m=0:=by simp only [f,real_inner_smul_left,plane,mul_zero]
      apply cover _ h (small.trans_le edge)
      intro isSing
      rcases cap _ isSing h with e|e|e
      · exact nt e
      · exact ut e
      · exact vt e
    exact (closedCore.inter closedDet).mem_of_tendsto lim inside
  have exterior(x:E3)(sing:x∈D.P)(nz:x≠0)(plane:inner ℝ x m=0):1≤‖x‖:=by
    by_contra! short
    obtain ⟨A,B⟩:=all x nz plane short.le
    exact a_nonzero_genuine_singularity_inside_a_first_merger_ball_cannot_belong_to_both_its_core_and_its_detached_material_traces D sing nz short A B
  obtain ⟨x,sing,nz,level,small⟩:=every_genuine_first_merger_of_an_unmarked_surface_has_a_nonzero_curvature_singularity_in_the_closed_unit_disk_of_every_central_plane_of_that_same_blowdown D flat
  exact ⟨all,exterior,x,sing,level,small.antisymm (exterior _ sing nz level),all _ nz level small⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.if_every_regular_interior_central_point_is_in_both_first_merger_traces_then_the_same_unit_circle_contains_a_genuine_singularity_and_the_punctured_interior_is_regular
