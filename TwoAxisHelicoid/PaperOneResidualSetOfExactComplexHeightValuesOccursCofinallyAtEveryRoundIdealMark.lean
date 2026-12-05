import TwoAxisHelicoid.PaperEveryTrueRoundIdealMarkSeesEveryFiniteComplexPhysicalHeightAtOriginalMaterialPoints
import Mathlib.Analysis.Complex.OpenMapping
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex TopologicalSpace
open scoped Topology

/-- Joint density of a holomorphic coordinate at every ideal mark gives
a *single* dense G-delta set of actual complex values which occur
exactly, cofinally in all ideal windows simultaneously. -/
theorem a_residual_set_of_exact_complex_values_occurs_at_every_mark_of_the_same_annulus
    {r t:ℝ}(rp:0<r)(_rt:r<t)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|r<‖z‖ ∧ ‖z‖<t})
    (cluster:∀u:ℂ,‖u‖=r→∀V∈𝓝 u,∀w:ℂ,∀ε>0,∃z∈V,r<‖z‖ ∧ ‖z‖<t ∧ ‖F z-w‖<ε):
    ∃G:Set ℂ,IsGδ G ∧ Dense G ∧ ∀w∈G,∀u:ℂ,‖u‖=r→∀V∈𝓝 u,∀d>r,
      ∃z∈V,r<‖z‖ ∧ ‖z‖< min t d ∧ F z=w:=by
  classical
  let Ω:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
  have oΩ:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have dense(V:Set ℂ)(u:ℂ)(hu:‖u‖=r)(near:V∈𝓝 u):Dense (F '' (V∩Ω)):=by
    intro w
    apply Metric.mem_closure_iff.mpr
    intro ε ep
    obtain ⟨z,zV,zr,zt,zw⟩:=cluster u hu V near w ε ep
    exact ⟨F z,⟨z,⟨zV,zr,zt⟩,rfl⟩,by rwa [dist_comm,dist_eq_norm]⟩
  have openImages:=an.is_constant_or_isOpen (complex_open_annulus_isPreconnected rp.le)
  have images:∀W⊆Ω,IsOpen W→IsOpen (F '' W):=by
    apply openImages.resolve_left
    rintro ⟨c,all⟩
    obtain ⟨z,_,zr,zt,near⟩:=cluster (r:ℂ) (by rw [norm_real,Real.norm_eq_abs,abs_of_pos rp]) univ univ_mem (c+1) (1/2) (by norm_num)
    rw [all z ⟨zr,zt⟩,show c-(c+1) = -1 from by ring] at near
    norm_num at near
  let I:={W:Set ℂ // W∈countableBasis ℂ ∧ ∃u∈W,‖u‖=r}
  have count:Set.Countable {W:Set ℂ|W∈countableBasis ℂ ∧ ∃u∈W,‖u‖=r}:=(countable_countableBasis ℂ).mono fun _ h=>h.1
  let _:Countable I:=count.to_subtype
  let A:=fun W:I=>F '' (W.val∩Ω)
  have op (W:I):IsOpen (A W):=images _ inter_subset_right ((isOpen_of_mem_countableBasis W.property.1).inter oΩ)
  have dn (W:I):Dense (A W):=by
    obtain ⟨u,hu,rad⟩:=W.property.2
    exact dense _ u rad ((isOpen_of_mem_countableBasis W.property.1).mem_nhds hu)
  refine ⟨⋂W:I,A W,IsGδ.iInter (fun W=>(op W).isGδ),dense_iInter_of_Gδ (fun W=>(op W).isGδ) dn,?_⟩
  intro w hw u hu V nv d rd
  have cut:V∩{z:ℂ|‖z‖<d}∈𝓝 u:=inter_mem nv ((isOpen_lt continuous_norm continuous_const).mem_nhds (hu.trans_lt rd))
  obtain ⟨W,inBasis,uW,inside⟩:=(isBasis_countableBasis ℂ).mem_nhds_iff.mp cut
  let i:I:=⟨W,inBasis,u,uW,hu⟩
  obtain ⟨z,⟨zW,zr,zt⟩,value⟩:=mem_iInter.mp hw i
  exact ⟨z,(inside zW).1,zr,lt_min zt (inside zW).2,value⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_residual_set_of_exact_complex_values_occurs_at_every_mark_of_the_same_annulus
