import TwoAxisHelicoid.PaperEveryDeletedNeighborhoodAtAnEssentialSingularityHitsEachSpecifiedComplexSegment
import TwoAxisHelicoid.PaperAtEveryTrueIdealMarkEveryGenuineComplexPhysicalHeightHitsEachSpecifiedNontrivialSegment
import Mathlib.Analysis.Complex.OpenMapping
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex TopologicalSpace
open scoped Topology

/-- On each prescribed complex affine line, a residual set of values of
a holomorphic function with an isolated essential singularity has
infinitely many preimages arbitrarily close to its puncture. -/
theorem every_complex_line_has_a_residual_set_of_infinite_valence_at_an_isolated_essential_singularity
    {t:ℝ}(pos:0<t)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<t})(no:¬MeromorphicAt F 0)
    (a b:ℂ)(bn:b≠0):
    ∃G:Set ℝ,IsGδ G ∧ Dense G ∧ ∀y∈G,∀d>0,
      {z:ℂ|0<‖z‖ ∧ ‖z‖< min t d ∧ F z=a+b*(y:ℂ)}.Infinite:=by
  classical
  let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<t}
  let L:=fun y:ℝ=>a+b*(y:ℂ)
  have ol:Continuous L:=continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have oΩ:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hit:=an_isolated_nonmeromorphic_holomorphic_function_hits_every_prescribed_segment_in_every_deleted_neighborhood F pos an no
  have dense(V:Set ℂ)(near:V∈𝓝 (0:ℂ)):Dense (L ⁻¹' (F '' (V∩Ω))):=by
    intro y
    apply Metric.mem_closure_iff.mpr
    intro ε ep
    have kp:0<ε/2:=half_pos ep
    have kn:((ε/2:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr kp.ne'
    obtain ⟨z,zV,zr,zt,x,xx,fx⟩:=hit V near (L y) (b*((ε/2:ℝ):ℂ)) (mul_ne_zero bn kn)
    refine ⟨y+(ε/2)*x,⟨z,⟨zV,zr,zt⟩,?_⟩,?_⟩
    · rw [fx];dsimp [L];push_cast;ring
    · rw [Real.dist_eq,show y-(y+(ε/2)*x)= -((ε/2)*x) from by ring,abs_neg,abs_mul,abs_of_pos kp]
      exact (mul_le_of_le_one_right kp.le (abs_le.mpr xx)).trans_lt (half_lt_self ep)
  have images:∀W⊆Ω,IsOpen W→IsOpen (F '' W):=by
    apply (an.is_constant_or_isOpen (complex_open_annulus_isPreconnected (le_refl (0:ℝ)))).resolve_left
    rintro ⟨c,all⟩
    obtain ⟨z,_,zr,zt,x,_,fx⟩:=hit univ univ_mem (c+I) 1 one_ne_zero
    rw [all z ⟨zr,zt⟩] at fx
    have im:=congrArg Complex.im fx
    simp only [add_im,I_im,one_mul,ofReal_im,add_zero] at im
    linarith
  let J:={W:Set ℂ // W∈countableBasis ℂ ∧ (0:ℂ)∈W}
  have count:Set.Countable {W:Set ℂ|W∈countableBasis ℂ ∧ (0:ℂ)∈W}:=(countable_countableBasis ℂ).mono fun _ h=>h.1
  let _:Countable J:=count.to_subtype
  let A:=fun W:J=>L ⁻¹' (F '' (W.val∩Ω))
  have op (W:J):IsOpen (A W):=(images _ inter_subset_right ((isOpen_of_mem_countableBasis W.property.1).inter oΩ)).preimage ol
  have dn (W:J):Dense (A W):=dense _ ((isOpen_of_mem_countableBasis W.property.1).mem_nhds W.property.2)
  refine ⟨⋂W:J,A W,IsGδ.iInter (fun W=>(op W).isGδ),dense_iInter_of_Gδ (fun W=>(op W).isGδ) dn,?_⟩
  intro y hy d dp
  let E:Set ℂ:={z|0<‖z‖ ∧ ‖z‖< min t d ∧ F z=L y}
  have cl:(0:ℂ)∈closure E:=by
    apply mem_closure_iff_nhds.mpr
    intro U nu
    have cut:U∩{z:ℂ|‖z‖<d}∈𝓝 (0:ℂ):=inter_mem nu ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using dp))
    obtain ⟨W,inBasis,uW,inside⟩:=(isBasis_countableBasis ℂ).mem_nhds_iff.mp cut
    let i:J:=⟨W,inBasis,uW⟩
    obtain ⟨z,⟨zW,zr,zt⟩,val⟩:=mem_iInter.mp hy i
    exact ⟨z,(inside zW).1,zr,lt_min zt (inside zW).2,val⟩
  intro fin
  have ce:IsClosed E:=fin.isClosed
  rw [ce.closure_eq] at cl
  exact (lt_irrefl (0:ℝ)) (by simpa using cl.1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_complex_line_has_a_residual_set_of_infinite_valence_at_an_isolated_essential_singularity
