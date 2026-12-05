import TwoAxisHelicoid.PaperEachSimpleClosedRimInATopologicalEndChartBoundsARelativelyCompactOriginalSideContainingTheFixedCoreOrATrueClosedDiskWithExactlyItsPrescribedBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Filter
open scoped Topology OnePoint
/-- The fixed compact genus of a punctured torus leaves a single end chart.
Any sufficiently distant simple rim bounds a relatively compact material side
containing either one fixed original point or a prescribed filling disk. -/
theorem every_sufficiently_remote_simple_closed_original_material_curve_bounds_a_relatively_compact_side_containing_one_fixed_core_or_its_own_continuous_disk
    (s:PaperSurface):
    ∃core:s.carrier,∃B>0,∀γ:sphere (0:ℂ) 1→s.carrier,IsEmbedding γ →
      (∀t,B<‖coordinateToEuclidean (s.position (γ t))‖) →
      ∃Ω:Set s.carrier,IsOpen Ω ∧ IsCompact (closure Ω) ∧ frontier Ω⊆range γ ∧
        (core∈Ω ∨ ∃F:ℂ→s.carrier,ContinuousOn F (closedBall 0 1) ∧
          (∀t:sphere (0:ℂ) 1,F t=γ t) ∧ ∀z∈ball (0:ℂ) 1,F z∈Ω):=by
  let _ : LocallyCompactSpace s.carrier:=ChartedSpace.locallyCompactSpace ℂ _
  obtain ⟨j,_,je,j0,_,_⟩:=paper_ball_components_outside_fixed_core s (ContinuousLinearEquiv.refl ℝ (Fin 3→ℝ))
  let V:=j '' ball (0:ℂ) 1
  have op:IsOpen V:=je.isOpenMap _ isOpen_ball
  have endIn:(∞:OnePoint s.carrier)∈V:=⟨0,mem_ball_self zero_lt_one,j0⟩
  have k:IsCompact ((OnePoint.some:s.carrier→OnePoint s.carrier) ⁻¹' V)ᶜ:=((OnePoint.isOpen_iff_of_mem' endIn).mp op).1
  have cX:Continuous (coordinateToEuclidean ∘ s.position):=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  obtain ⟨b,bound⟩:=(k.image cX).isBounded.exists_norm_le
  have nz:j (2:ℂ)≠∞:=by rw [←j0,ne_eq,je.injective.eq_iff];norm_num
  obtain ⟨q,eq⟩:=OnePoint.ne_infty_iff_exists.mp nz
  have off:(q:OnePoint s.carrier)∉V:=by
    rintro ⟨z,zb,e⟩
    have id:z=(2:ℂ):=je.injective (e.trans eq)
    simp [id] at zb
  let disc:V≃ₜcomplexUnitDisk:=(je.isEmbedding.homeomorphImage (ball (0:ℂ) 1)).symm
  refine ⟨q,max b 0+1,by linarith only [le_max_right b 0],?_⟩
  intro γ eγ far
  let Γ:= (OnePoint.some:s.carrier→OnePoint s.carrier) ∘ γ
  have fit:range Γ⊆V:=by
    rintro _ ⟨t,rfl⟩
    by_contra bad
    have contrary:=bound _ (mem_image_of_mem (coordinateToEuclidean ∘ s.position) (show γ t∈((OnePoint.some:s.carrier→OnePoint s.carrier) ⁻¹' V)ᶜ from bad))
    change ‖coordinateToEuclidean (s.position (γ t))‖≤b at contrary
    linarith only [contrary,far t,le_max_left b 0]
  obtain ⟨g,ge,inside,rim⟩:=a_closed_material_circle_in_a_true_open_disk_has_an_exact_schoenflies_filling op disc Γ (OnePoint.isOpenEmbedding_coe.isEmbedding.comp eγ) fit
  exact a_one_point_chart_filling_of_a_material_circle_selects_a_compact_side_containing_the_core_or_the_actual_parameter_disk q g ge (fun h=>off (inside h)) γ rim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_remote_simple_closed_original_material_curve_bounds_a_relatively_compact_side_containing_one_fixed_core_or_its_own_continuous_disk
