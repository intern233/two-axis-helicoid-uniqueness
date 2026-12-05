import TwoAxisHelicoid.PaperTrueEndDisksCutByOneCompleteAxisHaveSimplyConnectedComplementaryComponents
import TwoAxisHelicoid.PaperAxisComplementPlanar
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology

/-- A two-manifold has a parametrization by the entire complex plane of
a neighborhood of any prescribed point, contained in any prescribed open
set around that point. Only the underlying topological atlas is used. -/
theorem any_open_surface_neighborhood_contains_a_whole_plane_chart_centered_at_the_point
    {P:Type*}[TopologicalSpace P][ChartedSpace ℂ P](p:P){V:Set P}(vo:IsOpen V)(pv:p∈V):
    ∃e:ℂ→P,IsOpenEmbedding e ∧ e 0=p ∧ range e⊆V:=by
  let c:=chartAt ℂ p
  have src:p∈c.source:=mem_chart_source ℂ p
  have good:IsOpen (c '' (c.source∩V)):=c.isOpen_image_source_inter vo
  obtain ⟨r,rp,inc⟩:=Metric.isOpen_iff.mp good (c p) (mem_image_of_mem c ⟨src,pv⟩)
  let d:OpenPartialHomeomorph ℂ ℂ:=OpenPartialHomeomorph.univBall (c p) r
  have du:d.source=univ:=OpenPartialHomeomorph.univBall_source _ _
  have db:d.target=ball (c p) r:=OpenPartialHomeomorph.univBall_target _ rp
  have pos(z:ℂ):d z∈c '' (c.source∩V):=inc (db ▸ d.map_source (du ▸ mem_univ z))
  have dt(z:ℂ):d z∈c.target:=by obtain ⟨q,hq,eq⟩:=pos z;rw [←eq];exact c.map_source hq.1
  let e:=d.trans c.symm
  have all:e.source=univ:=by
    apply eq_univ_of_forall
    intro z
    change z∈d.source ∧ d z∈c.target
    exact ⟨du ▸ mem_univ z,dt z⟩
  refine ⟨e,e.isOpenEmbedding all,?_,?_⟩
  · change c.symm (d 0)=p
    rw [show d 0=c p from OpenPartialHomeomorph.univBall_apply_zero _ _,c.left_inv src]
  · rintro _ ⟨z,rfl⟩
    obtain ⟨q,hq,eq⟩:=pos z
    change c.symm (d z)∈V
    rw [←eq,c.left_inv hq.1]
    exact hq.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_open_surface_neighborhood_contains_a_whole_plane_chart_centered_at_the_point
