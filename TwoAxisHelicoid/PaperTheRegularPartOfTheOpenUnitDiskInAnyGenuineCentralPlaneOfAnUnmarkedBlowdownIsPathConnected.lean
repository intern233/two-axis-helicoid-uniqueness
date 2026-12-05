import TwoAxisHelicoid.PaperAnyFlatCentralPlaneOfAnArbitraryPuncturedTorusBlowdownContainsAtMostTwoNonzeroSingularities
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A countable subset of an open unit disk in an actual physical plane cannot disconnect
the remaining part of the disk. This applies in particular to the true curvature singularities. -/
theorem a_physical_open_unit_disk_stays_path_connected_after_removing_any_countable_planar_subset
    {m:E3}(unit:‖m‖=1){S:Set E3}(count:(S∩(normalReferencePlane m:Set E3)).Countable):
    IsPathConnected {x:E3|‖x‖<1 ∧ inner ℝ x m=0 ∧ x∉S}:=by
  let H:=normalReferencePlane m
  let E:=normalReferencePlaneCoordinates unit
  let e:ℂ≃ₜball (0:ℂ) 1:=Homeomorph.unitBall
  let f:=fun z:ℂ=>(E ((e z):ℂ):E3)
  have cf:Continuous f:=continuous_subtype_val.comp (E.continuous.comp (continuous_subtype_val.comp e.continuous))
  have inj:Injective f:=Subtype.val_injective.comp (E.injective.comp (Subtype.val_injective.comp e.injective))
  have cnt:(f ⁻¹' (S∩(H:Set E3))).Countable:=count.preimage inj
  have full:=Set.Countable.isPathConnected_compl_of_one_lt_rank (by simp : 1<Module.rank ℝ ℂ) cnt
  have eq:f '' (f ⁻¹' (S∩(H:Set E3)))ᶜ={x:E3|‖x‖<1 ∧ inner ℝ x m=0 ∧ x∉S}:=by
    ext x
    constructor
    · rintro ⟨z,ok,rfl⟩
      have norm:‖f z‖=‖((e z):ℂ)‖:=E.norm_map _
      have plane:f z∈H:=(E ((e z):ℂ)).property
      exact ⟨norm ▸ mem_ball_zero_iff.mp (e z).property,(normalReferencePlane_mem _ _).mp plane,fun bad=>ok ⟨bad,plane⟩⟩
    · rintro ⟨room,xP,good⟩
      let v:H:=⟨x,(normalReferencePlane_mem _ _).mpr xP⟩
      let w:=E.symm v
      have wroom:‖w‖<1:=(E.symm.norm_map v).trans_lt room
      let y:ball (0:ℂ) 1:=⟨w,mem_ball_zero_iff.mpr wroom⟩
      have inv:f (e.symm y)=x:=by
        dsimp only [f];rw [e.apply_symm_apply];exact congrArg Subtype.val (E.apply_symm_apply v)
      refine ⟨e.symm y,fun bad=>good ?_,inv⟩
      exact inv ▸ bad.1
  rw [←eq]
  exact full.image' cf.continuousOn

theorem the_regular_part_of_the_open_unit_disk_in_any_genuine_first_merger_central_plane_is_path_connected
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0):
    IsPathConnected {x:E3|‖x‖<1 ∧ inner ℝ x m=0 ∧ x∉D.P}:=by
  obtain ⟨u,v,h⟩:=every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat
  apply a_physical_open_unit_disk_stays_path_connected_after_removing_any_countable_planar_subset flat.1
  apply (((finite_singleton v).insert u).insert (0:E3)).countable.mono
  intro x hx
  exact h x hx.1 ((normalReferencePlane_mem _ _).mp hx.2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_physical_open_unit_disk_stays_path_connected_after_removing_any_countable_planar_subset
#print axioms TwoAxisHelicoid.Paper.the_regular_part_of_the_open_unit_disk_in_any_genuine_first_merger_central_plane_is_path_connected
