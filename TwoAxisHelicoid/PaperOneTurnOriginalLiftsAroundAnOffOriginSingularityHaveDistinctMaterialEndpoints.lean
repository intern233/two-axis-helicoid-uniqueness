import TwoAxisHelicoid.PaperTheMaterialMonodromyOfEveryOffOriginProjectedCircleSurroundingAnyTrueSingularPointIsNontrivial
import TwoAxisHelicoid.LoopOrientationCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex
open scoped Topology

/-- Any closed lift of one traversal of a circle descends to a material
circle, preserving its exact projected parametrization and its full range. -/
theorem a_closed_interval_lift_of_any_once_parametrized_circle_descends_with_its_exact_material_range
    {M:Type*}[TopologicalSpace M]{Z:Type*}(p:unitInterval→M)(cp:Continuous p)(ends:p 0=p 1)
    (e:OrientationCircle ≃ₜ sphere (0:ℂ) 1)(P:M→Z)(j:sphere (0:ℂ) 1→Z)
    (track:∀t:unitInterval,P (p t)=j (e ((t.1:ℝ):OrientationCircle))):
    ∃γ:sphere (0:ℂ) 1→M,Continuous γ ∧ (∀z,P (γ z)=j z) ∧ range γ=range p:=by
  let loop:Path (p 0) (p 0):=⟨⟨p,cp⟩,rfl,ends.symm⟩
  obtain ⟨u,eu,ru⟩:=loop_as_orientation_circle loop
  refine ⟨u ∘ e.symm,u.continuous.comp e.symm.continuous,?_,?_⟩
  · intro z
    let x:=AddCircle.equivIco (1:ℝ) 0 (e.symm z)
    let t:unitInterval:=⟨x.1,x.2.1,by simpa using x.2.2.le⟩
    have ht:((t.1:ℝ):OrientationCircle)=e.symm z:=AddCircle.coe_equivIco
    change P (u (e.symm z))=j z
    rw [←ht,eu]
    exact (track t).trans (by rw [ht,e.apply_symm_apply])
  · rw [e.symm.surjective.range_comp]
    exact ru

/-- At all large indices the endpoints of any sufficiently flat material
path over a single traversal of a circle enclosing the singularity differ.
The choice of phase and orientation is arbitrary. -/
theorem every_single_turn_lift_around_a_true_off_origin_singularity_in_a_sufficiently_thin_slab_has_distinct_material_endpoints
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {o:E3}(nz:o≠0)(blow:∀V∈𝓝 o,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈V ∧ B<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    {c:E3}{r:ℝ}(same:c 1=o 1)(inside:‖physicalTwoAxisAmbientProjection o-physicalTwoAxisAmbientProjection c‖<r)(small:r<‖c‖):
    let Q:=physicalTwoAxisAmbientProjection
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃h>0,∀ᶠ i in atTop,∀ (e:OrientationCircle ≃ₜ sphere (0:ℂ) 1)(p:unitInterval→s.carrier),Continuous p→
      (∀t:unitInterval,Q (X i (p t))=Q c+r • (e ((t.1:ℝ):OrientationCircle):ℂ))→
      (∀t,|(X i (p t)) 1-o 1|≤h)→p 0≠p 1:=by
  intro Q X
  obtain ⟨h,hp,ev⟩:=a_circle_enclosing_any_true_nonzero_singularity_in_its_open_projected_disk_has_no_closed_low_material_lift
    s ap sh nz blow same inside small
  refine ⟨h,hp,?_⟩
  filter_upwards [ev] with i excludes e p cp edge slab ends
  obtain ⟨γ,cγ,val,rng⟩:=a_closed_interval_lift_of_any_once_parametrized_circle_descends_with_its_exact_material_range
    p cp ends e (Q ∘ X i) (fun t=>Q c+r • (t:ℂ)) edge
  apply excludes
  refine ⟨γ,cγ,val,?_⟩
  intro t
  obtain ⟨u,hu⟩:=rng ▸ mem_range_self t
  rw [←hu]
  exact slab u

/-- A one-turn parametrization of the upper tangent circle starts at its
lowest point, where the unit radial vector is minus the imaginary unit. -/
def upperTangentCircleTurn:OrientationCircle ≃ₜ sphere (0:ℂ) 1:=
  orientationCircleHomeomorph.trans (Homeomorph.mulLeft (⟨-Complex.I,mem_sphere_zero_iff_norm.mpr (by simp)⟩:Circle))

theorem upper_tangent_circle_turn_at_real_time (t:ℝ):
    (upperTangentCircleTurn (t:OrientationCircle):ℂ)=
      (-Complex.I)*Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I):=by
  change (-Complex.I)*(orientationCircleHomeomorph (t:OrientationCircle):ℂ)=_
  simp [orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Circle.coe_exp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_single_turn_lift_around_a_true_off_origin_singularity_in_a_sufficiently_thin_slab_has_distinct_material_endpoints
#print axioms TwoAxisHelicoid.Paper.upper_tangent_circle_turn_at_real_time
