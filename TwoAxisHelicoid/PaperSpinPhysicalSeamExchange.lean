import TwoAxisHelicoid.PaperSpinTwoSphericalPieces
import TwoAxisHelicoid.PaperSpinMergePhysicalCharts
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinTwoSphericalPieces
open Set Filter Function Topology Metric
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y I J:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] (P:SpinTwoSphericalPieces Y I J)

theorem exterior_crosses {F:SpinSphereDiffeomorphism} (agree:∀p∈P.seamB,(F:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] P.transition):
    ∃u,u∉(P.B.disk P.j).disk (P.B.cut P.j) ∧ F u∈P.A.openHole P.i:=by
  obtain ⟨p,bd,cl⟩:=P.B.one_seam_exterior_accumulates P.j
  have fc:F p∈P.seamA:=by rw [←P.extended_image agree];exact mem_image_of_mem F bd
  have near:∀ᶠ u in 𝓝 p,F u=P.transition u ∧ u∈P.transition.source ∧ (F u∉P.A.openHole P.i→F u∈P.A.core):=by
    filter_upwards [agree p bd,P.transition.open_source.mem_nhds (P.seam_source bd),F.continuous.continuousAt (P.A.only_hole_near_circle P.i fc)] with u e s t using ⟨e,s,t⟩
  obtain ⟨u,⟨bc,outside⟩,eq,src,nearA⟩:=((mem_closure_iff_frequently.mp cl).and_eventually near).exists
  refine ⟨u,outside,?_⟩
  by_contra absent
  have ac:=nearA absent
  have tr:F u=P.c (P.d.symm u):=eq
  have left:P.d.symm u∈P.leftPart:=⟨F u,ac,(congrArg P.c.symm tr).trans (P.c.left_inv src.2)⟩
  have both:P.d.symm u∈spinSphericalPort P.B P.d P.j:=by rw [P.shared];exact P.onlySeam ⟨left,mem_image_of_mem P.d.symm bc⟩
  obtain ⟨v,bv,e⟩:=both
  have vu:v=u:=P.d.symm.toOpenPartialHomeomorph.injOn (P.rightTarget (P.B.circle_inside P.j bv)) (P.rightTarget bc) e
  exact outside (image_mono sphere_subset_closedBall (show u∈P.seamB from vu ▸ bv))

theorem swaps_sides {F:SpinSphereDiffeomorphism} (agree:∀p∈P.seamB,(F:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] P.transition):
    F '' ((P.B.disk P.j).disk (P.B.cut P.j))ᶜ=P.A.openHole P.i ∧
      F '' P.B.openHole P.j=((P.A.disk P.i).disk (P.A.cut P.i))ᶜ:=by
  exact spin_sphere_diffeomorphism_swaps_disks (P.B.disk P.j) (P.A.disk P.i) (P.B.positive _) (P.A.positive _) (P.B.margin _) (P.A.margin _) F
    (P.extended_image agree) (P.exterior_crosses agree)

theorem extended_cross {F:SpinSphereDiffeomorphism} (agree:∀p∈P.seamB,(F:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] P.transition)
    {x z:Y} (xl:x∈P.leftPart) (zr:z∈P.rightPart) (equal:P.c x=F (P.d z)):x=z:=by
  have ac:P.c x∈P.A.core:=P.image_left ▸ mem_image_of_mem P.c xl
  have bc:P.d z∈P.B.core:=P.image_right ▸ mem_image_of_mem P.d zr
  have bd:P.d z∈P.seamB:=by
    by_contra out
    rcases (P.B.disk P.j).outside_boundary out with bad|outer
    · exact bc (mem_iUnion.mpr ⟨P.j,bad⟩)
    · have img:F (P.d z)∈P.A.openHole P.i:=(P.swaps_sides agree).1 ▸ mem_image_of_mem F outer
      exact ac (mem_iUnion.mpr ⟨P.i,equal ▸ img⟩)
  have recover:P.d.symm (P.d z)=z:=P.d.left_inv (P.right_src zr)
  have csz:z∈P.c.source:=recover ▸ (show P.d.symm (P.d z)∈P.c.source from (P.seam_source bd).2)
  apply P.c.toOpenPartialHomeomorph.injOn (P.left_src xl) csz
  exact equal.trans (((agree _ bd).self_of_nhds).trans (congrArg P.c recover))

theorem compatible_germs {F:SpinSphereDiffeomorphism} (agree:∀p∈P.seamB,(F:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] P.transition):
    ∀x∈P.leftPart∩P.rightPart,(P.c:Y→SpinRiemannSphere)=ᶠ[𝓝 x] (P.d.trans F.toPartialDiffeomorph):=by
  intro x both
  have h:x∈spinSphericalPort P.B P.d P.j:=by rw [P.shared];exact P.onlySeam both
  obtain ⟨v,vb,rfl⟩:=h
  have vt:=P.rightTarget (P.B.circle_inside P.j vb)
  have ds:=P.d.map_target vt
  have center:P.d (P.d.symm v)=v:=P.d.right_inv vt
  have go:Tendsto P.d (𝓝 (P.d.symm v)) (𝓝 v):=by
    have atv:Tendsto P.d (𝓝 (P.d.symm v)) (𝓝 (P.d (P.d.symm v))):=(P.d.toOpenPartialHomeomorph.continuousAt ds).tendsto
    simpa only [center] using atv
  filter_upwards [go (agree _ vb),P.d.open_source.mem_nhds ds] with y he dy
  change F (P.d y)=P.c (P.d.symm (P.d y)) at he
  exact (congrArg P.c (P.d.left_inv dy)).symm.trans he.symm

end TwoAxisHelicoid.Paper.SpinTwoSphericalPieces
#print axioms TwoAxisHelicoid.Paper.SpinTwoSphericalPieces.swaps_sides
#print axioms TwoAxisHelicoid.Paper.SpinTwoSphericalPieces.extended_cross
#print axioms TwoAxisHelicoid.Paper.SpinTwoSphericalPieces.compatible_germs
