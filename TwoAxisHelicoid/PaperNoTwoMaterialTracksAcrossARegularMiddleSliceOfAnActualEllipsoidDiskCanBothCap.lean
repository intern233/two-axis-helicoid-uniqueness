import TwoAxisHelicoid.PaperSeparatedMaterialSheetsAcrossOneRegularSliceCannotBeCappedInBothHalfspacesOfASinglePlanarDisk
import TwoAxisHelicoid.PaperOffOriginPhysicalEllipsoidDiskComponents
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology

private theorem injective_access_track_is_an_arc
    (f:C(unitInterval,Schoenflies.Plane))(inj:Injective f) :
    Schoenflies.IsArcBetween (range f) (f 0) (f 1) := by
  let g := f ∘ Set.projIcc 0 1 (zero_le_one: (0:ℝ)≤1)
  have val (u:ℝ) (hu:u∈Icc 0 1) : g u=f ⟨u,hu⟩ := by
    dsimp [g];rw [Set.projIcc_of_mem _ hu]
  refine ⟨g,(f.continuous.comp continuous_projIcc).continuousOn,?_,?_,val 0 ⟨le_rfl,zero_le_one⟩,val 1 ⟨zero_le_one,le_rfl⟩⟩
  · intro u hu v hv eq
    rw [val u hu,val v hv] at eq
    exact congrArg Subtype.val (inj eq)
  · ext z;constructor
    · rintro ⟨u,hu,rfl⟩;exact ⟨_,rfl⟩
    · rintro ⟨t,rfl⟩;exact ⟨t,t.property,val t t.property⟩

/-- A criterion entirely in the material topology. Both outgoing tracks
in each halfspace start at the tested fiber and run to its corresponding
cap. They may have arbitrary length. -/
theorem a_pair_of_distinct_projection_hits_in_an_actual_open_disk_cannot_have_two_sided_material_track_access
    {M:Type*} [TopologicalSpace M] (disk:M≃ₜcomplexUnitDisk)
    (H:M→ℂ) (cont:Continuous H) {p q:M} (same:H p=H q)
    (regular:IsLocalHomeomorphOn H {v | (H v).re=(H p).re})
    (arms:∀σ:ℝ,σ=1 ∨ σ= -1 →
      ∃g f:C(unitInterval,M), g 0=p ∧ f 0=q ∧ Injective g ∧ Injective f ∧
        (∀ t:unitInterval,0<t → 0<σ*((H (g t)).re-(H p).re) ∧ 0<σ*((H (f t)).re-(H p).re)) ∧
        JoinedIn {v|0<σ*((H v).re-(H p).re)} (g 1) (f 1)) : p=q := by
  by_contra ne
  let e:M≃ₜSchoenflies.Plane:=disk.trans ((Homeomorph.unitBall (E:=ℂ)).symm.trans Complex.orthonormalBasisOneI.repr.toHomeomorph)
  let h:=H ∘ e.symm
  have val(v:M):h (e v)=H v:=by simp [h]
  have reg:IsLocalHomeomorphOn h {v|(h v).re=(h (e p)).re}:=regular.comp e.symm.isLocalHomeomorph.isLocalHomeomorphOn (by
    intro v hv;exact hv.trans (congrArg Complex.re (val p)))
  apply two_sheets_over_one_point_of_a_regular_slice_cannot_be_capped_in_both_open_halfspaces_of_one_material_disk
    h (cont.comp e.symm.continuous) (e.injective.ne ne) ((val p).trans (same.trans (val q).symm)) reg
  intro σ sg U
  obtain ⟨g,f,g0,f0,gi,fi,inside,caps⟩:=arms σ sg
  let E (g:C(unitInterval,M)):C(unitInterval,Schoenflies.Plane):=⟨e ∘ g,e.continuous.comp g.continuous⟩
  have arc (g:C(unitInterval,M)) (gi:Injective g) {v:M} (g0:g 0=v):
      Schoenflies.IsArcBetween (range (E g)) (e v) (e (g 1)) := by
    rw [←g0]
    exact injective_access_track_is_an_arc (E g) (e.injective.comp gi)
  have sub(g:C(unitInterval,M)) {v:M} (g0:g 0=v)
      (pos:∀t:unitInterval,0<t→0<σ*((H (g t)).re-(H p).re)) :
      range (E g) \ {e v} ⊆ U := by
    rintro _ ⟨⟨t,rfl⟩,notzero⟩
    have nz:t≠0:=by intro tz;apply notzero;change e (g t)=e v;rw [tz,g0]
    change 0<σ*((h (e (g t))).re-(h (e p)).re)
    rw [val,val]
    exact pos t (lt_of_le_of_ne t.property.1 (Ne.symm nz))
  refine ⟨e (g 1),e (f 1),range (E g),range (E f),arc g gi g0,
    sub g g0 (fun t ht=>(inside t ht).1),arc f fi f0,sub f f0 (fun t ht=>(inside t ht).2),?_⟩
  obtain ⟨c,atc⟩:=caps
  refine ⟨c.map e.continuous,fun t=>?_⟩
  change 0<σ*((h (e (c t))).re-(h (e p)).re)
  rw [val,val];exact atc t

/-- Every actual connected component of an off-origin ellipsoid at every
sufficiently small scale has the two-sided obstruction, with no lines
or end asymptote assumed for the original surface. -/
theorem every_original_off_origin_ellipsoid_component_excludes_two_distinct_sheets_capped_on_both_sides_of_one_regular_slice
    (s:PaperSurface)(T:E3≃L[ℝ]E3){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    (c:E3){r:ℝ}(margin:r<‖c‖):
    let V:=fun i=>((fun q:s.carrier=>a i • T (coordinateToEuclidean (s.position q))) ⁻¹' ball c r)
    ∀ᶠ i in atTop,∀p∈V i,
      let D:=connectedComponentIn (V i) p
      ∀(H:D→ℂ),Continuous H→∀u v:D,H u=H v →
        IsLocalHomeomorphOn H {w|(H w).re=(H u).re} →
        (∀σ:ℝ,σ=1 ∨ σ= -1 →
          ∃g f:C(unitInterval,D), g 0=u ∧ f 0=v ∧ Injective g ∧ Injective f ∧
            (∀t:unitInterval,0<t→0<σ*((H (g t)).re-(H u).re) ∧ 0<σ*((H (f t)).re-(H u).re)) ∧
            JoinedIn {w|0<σ*((H w).re-(H u).re)} (g 1) (f 1)) → u=v := by
  intro V
  filter_upwards [actual_off_origin_ellipsoid_eventually_has_disk_components s T a ap sh c r margin] with i disks
  intro p pin D H cont u v same regular arms
  obtain ⟨disk⟩ := disks p pin
  exact a_pair_of_distinct_projection_hits_in_an_actual_open_disk_cannot_have_two_sided_material_track_access
    disk H cont same regular arms
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_off_origin_ellipsoid_component_excludes_two_distinct_sheets_capped_on_both_sides_of_one_regular_slice
