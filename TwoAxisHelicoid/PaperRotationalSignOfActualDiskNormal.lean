import TwoAxisHelicoid.PaperRegularLeafConormalData
import TwoAxisHelicoid.PaperActualOrderedFlatDisks
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Matrix
open scoped Topology RealInnerProductSpace ContDiff

theorem PhysicalLeafConormalData.euclidean_test_normal {U:Set E3}(R:PhysicalLeafConormalData U)
    {Z:ℂ→E3}{z:ℂ}{T:ℂ→L[ℝ]E3}(der:HasFDerivAt Z T z)
    (inside:∀ᶠ w in 𝓝 z,Z w∈U)(v:ℂ):inner ℝ (T v) (R.normal (Z z))=0:=by
  have test:=R.orthogonal (surfaceCartesianEquiv ∘ Z) z _ (surfaceCartesianEquiv.hasFDerivAt.comp z der)
    (by simpa only [Function.comp_apply,surfaceEuclidean_toCartesian] using inside) v
  simpa only [ContinuousLinearMap.comp_apply,Function.comp_apply,ContinuousLinearEquiv.coe_coe,surfaceEuclidean_toCartesian] using test

/-- On a connected immersed parameter disk, a spatial symmetry which
reverses the normal at one point reverses it everywhere. -/
theorem conormal_on_invariant_physical_disk_has_constant_reversing_sign
    {U:Set E3}(R:PhysicalLeafConormalData U)(H:E3 ≃ₗᵢ[ℝ] E3)
    (inv:MapsTo H U U)(W:ℂ→E3)(onto:W '' ball (0:ℂ) 1=U)
    (regular:∀z∈ball (0:ℂ) 1,DifferentiableAt ℝ W z ∧ Injective (fderiv ℝ W z))
    {p:E3}(base:p∈U)(seed:R.normal (H p)= -H (R.normal p)):
    ∀y∈U,R.normal (H y)= -H (R.normal y):=by
  let D:=ball (0:ℂ) 1
  let _ : ConnectedSpace D:=isConnected_iff_connectedSpace.mp (isConnected_ball (x:=(0:ℂ)) (by norm_num : (0:ℝ)<1))
  have maps:MapsTo W D U:=fun z hz=>onto ▸ mem_image_of_mem W hz
  let f:=fun w:D=>R.normal (H (W w))
  let g:=fun w:D=>H (R.normal (W w))
  have cw:Continuous (fun w:D=>W w):=continuousOn_iff_continuous_domRestrict.mp fun z hz=>(regular z hz).1.continuousAt.continuousWithinAt
  have cf:Continuous f:=R.continuous_normal.comp_continuous (H.continuous.comp cw) (fun z=>inv (maps z.property))
  have cg:Continuous g:=H.continuous.comp (R.continuous_normal.comp_continuous cw (fun z=>maps z.property))
  have signs(z:D):f z=g z ∨ f z= -g z:=by
    set T:ℂ→L[ℝ]E3:=fderiv ℝ W z
    have der:HasFDerivAt W T z:=(regular z z.property).1.hasFDerivAt
    have nb:∀ᶠ w in 𝓝 (z:ℂ),W w∈U:=Filter.eventually_of_mem (isOpen_ball.mem_nhds z.property) fun w hw=>maps hw
    have dr:=H.toContinuousLinearEquiv.hasFDerivAt.comp (z:ℂ) der
    have a(v:ℂ):inner ℝ (H (T v)) (g z)=0:=(H.inner_map_map ..).trans (R.euclidean_test_normal der nb v)
    have b(v:ℂ):inner ℝ (H (T v)) (f z)=0:=R.euclidean_test_normal dr (nb.mono fun w hw=>inv hw) v
    exact regular_plane_unit_normal_choices (T:=H.toContinuousLinearEquiv.toContinuousLinearMap.comp T)
      (H.injective.comp (regular z z.property).2) ((H.norm_map _).trans (R.unit _ (maps z.property))) (R.unit _ (inv (maps z.property))) a b
  let P:Set D:={w|f w= -g w}
  have closed:IsClosed P:=isClosed_eq cf cg.neg
  have compl:Pᶜ={w|f w=g w}:=by
    ext w
    change (¬f w= -g w)↔f w=g w
    refine ⟨(signs w).resolve_right,?_⟩
    intro plus minus
    have eq:g w= -g w:=plus.symm.trans minus
    have n:‖g w‖=1:=(H.norm_map _).trans (R.unit _ (maps w.property))
    have h:=congrArg (fun v:E3=>inner ℝ (g w) v) eq
    rw [inner_neg_right,real_inner_self_eq_norm_sq,n,one_pow] at h
    norm_num at h
  have op:IsOpen P:=isClosed_compl_iff.mp (compl ▸ isClosed_eq cf cg)
  obtain ⟨v,hv,vp⟩:=onto.symm ▸ base
  have all: P=univ:=(show IsClopen P from ⟨closed,op⟩).eq_univ ⟨⟨v,hv⟩,show R.normal (H (W v))= -H (R.normal (W v)) from vp.symm ▸ seed⟩
  intro y hy
  obtain ⟨w,hw,rfl⟩:=onto.symm ▸ hy
  exact (show (⟨w,hw⟩:D)∈P from all ▸ mem_univ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalLeafConormalData.euclidean_test_normal
#print axioms TwoAxisHelicoid.Paper.conormal_on_invariant_physical_disk_has_constant_reversing_sign
