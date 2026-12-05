import TwoAxisHelicoid.PaperAtEveryTrueIdealMarkEveryGenuineComplexPhysicalHeightHitsEachSpecifiedNontrivialSegment
import Mathlib.Analysis.Complex.OpenMapping
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex TopologicalSpace
open scoped Topology

/-- Exact coverage of all segments upgrades to an independent residual
set of exactly attained parameters on *every prescribed complex line*.
No exceptional real height has to be discarded for this conclusion. -/
theorem a_residual_set_of_exact_parameters_on_every_prescribed_complex_line_is_seen_at_all_ideal_marks
    {r t:ℝ}(rp:0<r)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|r<‖z‖ ∧ ‖z‖<t})
    (hit:∀u:ℂ,‖u‖=r→∀V∈𝓝 u,∀a b:ℂ,b≠0→∃z∈V,r<‖z‖ ∧ ‖z‖<t ∧ ∃x∈Icc (-1:ℝ) 1,F z=a+b*(x:ℂ))
    (a b:ℂ)(bn:b≠0):
    ∃G:Set ℝ,IsGδ G ∧ Dense G ∧ ∀y∈G,∀u:ℂ,‖u‖=r→∀V∈𝓝 u,∀d>r,
      {z:ℂ|z∈V ∧ r<‖z‖ ∧ ‖z‖< min t d ∧ F z=a+b*(y:ℂ)}.Infinite:=by
  classical
  let Ω:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
  let L:=fun y:ℝ=>a+b*(y:ℂ)
  have ol:Continuous L:=continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have oΩ:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have dense(V:Set ℂ)(u:ℂ)(hu:‖u‖=r)(near:V∈𝓝 u):Dense (L ⁻¹' (F '' (V∩Ω))):=by
    intro y
    apply Metric.mem_closure_iff.mpr
    intro ε ep
    let k:ℝ:=ε/2
    have kp:0<k:=half_pos ep
    have kn:(k:ℂ)≠0:=Complex.ofReal_ne_zero.mpr kp.ne'
    obtain ⟨z,zV,zr,zt,x,xx,fx⟩:=hit u hu V near (L y) (b*k) (mul_ne_zero bn kn)
    refine ⟨y+k*x,⟨z,⟨zV,zr,zt⟩,?_⟩,?_⟩
    · rw [fx];dsimp [L];push_cast;ring
    · rw [Real.dist_eq,show y-(y+k*x)= -(k*x) from by ring,abs_neg,abs_mul,abs_of_pos kp]
      exact (mul_le_of_le_one_right kp.le (abs_le.mpr xx)).trans_lt (half_lt_self ep)
  have openImages:=an.is_constant_or_isOpen (complex_open_annulus_isPreconnected rp.le)
  have images:∀W⊆Ω,IsOpen W→IsOpen (F '' W):=by
    apply openImages.resolve_left
    rintro ⟨c,all⟩
    obtain ⟨z,_,zr,zt,x,_,fx⟩:=hit (r:ℂ) (by rw [norm_real,Real.norm_eq_abs,abs_of_pos rp]) univ univ_mem (c+I) 1 one_ne_zero
    rw [all z ⟨zr,zt⟩] at fx
    have im:=congrArg Complex.im fx
    simp only [add_im,I_im,one_mul,ofReal_im,add_zero] at im
    linarith
  let I:={W:Set ℂ // W∈countableBasis ℂ ∧ ∃u∈W,‖u‖=r}
  have count:Set.Countable {W:Set ℂ|W∈countableBasis ℂ ∧ ∃u∈W,‖u‖=r}:=(countable_countableBasis ℂ).mono fun _ h=>h.1
  let _:Countable I:=count.to_subtype
  let A:=fun W:I=>L ⁻¹' (F '' (W.val∩Ω))
  have op (W:I):IsOpen (A W):=(images _ inter_subset_right ((isOpen_of_mem_countableBasis W.property.1).inter oΩ)).preimage ol
  have dn (W:I):Dense (A W):=by
    obtain ⟨u,hu,rad⟩:=W.property.2
    exact dense _ u rad ((isOpen_of_mem_countableBasis W.property.1).mem_nhds hu)
  refine ⟨⋂W:I,A W,IsGδ.iInter (fun W=>(op W).isGδ),dense_iInter_of_Gδ (fun W=>(op W).isGδ) dn,?_⟩
  intro y hy u hu V nv d rd
  let E:Set ℂ:={z|z∈V ∧ r<‖z‖ ∧ ‖z‖< min t d ∧ F z=L y}
  have cl:u∈closure E:=by
    apply mem_closure_iff_nhds.mpr
    intro U nu
    have cut:(V∩U)∩{z:ℂ|‖z‖<d}∈𝓝 u:=inter_mem (inter_mem nv nu) ((isOpen_lt continuous_norm continuous_const).mem_nhds (hu.trans_lt rd))
    obtain ⟨W,inBasis,uW,inside⟩:=(isBasis_countableBasis ℂ).mem_nhds_iff.mp cut
    let i:I:=⟨W,inBasis,u,uW,hu⟩
    obtain ⟨z,⟨zW,zr,zt⟩,val⟩:=mem_iInter.mp hy i
    exact ⟨z,(inside zW).1.2,(inside zW).1.1,zr,lt_min zt (inside zW).2,val⟩
  intro fin
  have ce:IsClosed E:=fin.isClosed
  rw [ce.closure_eq] at cl
  have impossible:=cl.2.1
  rw [hu] at impossible
  exact lt_irrefl _ impossible
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_residual_set_of_exact_parameters_on_every_prescribed_complex_line_is_seen_at_all_ideal_marks
