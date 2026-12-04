import TwoAxisHelicoid.NormalPlaneComplexCoordinates
import TwoAxisHelicoid.PaperStatements
import Mathlib.Topology.ClusterPt

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Function Topology InnerProductSpace

/-- A countable grid avoiding the singular origin is dense in the
entire plane. It is supplied independently of any sequence of scales. -/
theorem exists_dense_nonzero_equatorial_grid {m:E3}(unit:‖m‖=1):
    ∃g:ℕ→E3,(∀k,inner ℝ (g k) m=0) ∧ (∀k,g k≠0) ∧
      ∀x:E3,inner ℝ x m=0→∀r:ℝ,0<r→∃k:ℕ,dist (g k) x<r:=by
  let U:=({(0:ℂ)}ᶜ:Set ℂ)
  let _ : Nonempty U:=⟨⟨1,one_ne_zero⟩⟩
  let d:ℕ→U:=TopologicalSpace.denseSeq U
  have hd:DenseRange (fun k=>(d k:ℂ)):=(denseRange_subtype_val.mpr (dense_compl_singleton (0:ℂ))).comp
    (TopologicalSpace.denseRange_denseSeq U) continuous_subtype_val
  let E:=normalReferencePlaneCoordinates unit
  let g(k:ℕ):E3:=E (d k:ℂ)
  refine ⟨g,fun k=>(normalReferencePlane_mem m _).mp (E (d k:ℂ)).property,?_,?_⟩
  · intro k eq
    have h:E (d k:ℂ)=0:=Subtype.ext eq
    exact (d k).property (E.injective (h.trans E.map_zero.symm))
  · intro x rect r rp
    let v:normalReferencePlane m:=⟨x,(normalReferencePlane_mem m x).mpr rect⟩
    obtain ⟨k,near⟩:=Metric.denseRange_iff.mp hd (E.symm v) r rp
    refine ⟨k,?_⟩
    change dist (E (d k:ℂ)) v<r
    rw [←E.apply_symm_apply v,E.dist_map]
    rwa [dist_comm]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exists_dense_nonzero_equatorial_grid
