import TwoAxisHelicoid.PaperProperProjectionFromEndInverseDisks
import TwoAxisHelicoid.PaperQuantitativeTransversePlaneProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- A scalar end coordinate need only dominate physical tangent speed at the center for its local inverse to have a uniform physical Lipschitz bound. -/
theorem expanding_complex_end_projection_has_locally_controlled_physical_inverses
    {M V:Type*} [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X:M→V) (G:M→ℂ) (e:OpenPartialHomeomorph M ℂ) {p:M} (inside:p∈e.source)
    {U:Set M} (op:IsOpen U) (pu:p∈U) {C:ℝ} (Cpos:0≤C)
    (smooth:ContDiffAt ℝ 1 (X ∘ e.symm) (e p)) (inj:Injective (fderiv ℝ (X ∘ e.symm) (e p)))
    (analytic:ContDiffAt ℝ 1 (G ∘ e.symm) (e p))
    (speed:∀v:ℂ,‖fderiv ℝ (X ∘ e.symm) (e p) v‖≤C*‖fderiv ℝ (G ∘ e.symm) (e p) v‖):
    (∃b:OpenPartialHomeomorph M ℂ,p∈b.source ∧ EqOn G b b.source) ∧
    ∃r>0,∃D:PhysicalProjectionInverseDisk G X U (C+1) p r,∀ᶠ q in 𝓝 p,D.sectionMap (G q)=q:=by
  let Y:=X ∘ e.symm
  let F:=G ∘ e.symm
  let w:=e p
  let D:=fderiv ℝ Y w
  let T:=fderiv ℝ F w
  have trans:Injective T:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hz
    have zz:T v=0:=hz
    have b:=speed v
    change ‖D v‖≤C*‖T v‖ at b
    rw [zz,norm_zero,mul_zero] at b
    exact inj ((norm_le_zero_iff.mp b).trans D.map_zero.symm)
  let L:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective T.toLinearMap ⟨trans,LinearMap.surjective_of_injective (f:=T.toLinearMap) trans⟩).toContinuousLinearEquiv
  have ystrict:HasStrictFDerivAt Y D w:=smooth.hasStrictFDerivAt one_ne_zero
  have diff:HasStrictFDerivAt F (L:ℂ→L[ℝ]ℂ) w:=analytic.hasStrictFDerivAt one_ne_zero
  let H:=diff.toOpenPartialHomeomorph F
  let B:=e.trans H
  have wh:w∈H.source:=diff.mem_toOpenPartialHomeomorph_source
  have pb:p∈B.source:=⟨inside,wh⟩
  have actual(q:M)(hq:q∈B.source):G q=B q:=by change G q=G (e.symm (e q));rw [e.left_inv hq.1]
  have atG:G p=F w:=actual p pb
  refine ⟨⟨B,pb,actual⟩,?_⟩
  have inv:HasStrictFDerivAt H.symm (L.symm:ℂ→L[ℝ]ℂ) (F w):=diff.to_localInverse
  have back:H.symm (F w)=w:=H.left_inv wh
  have slope:‖D.comp (L.symm:ℂ→L[ℝ]ℂ)‖≤C:=by
    apply ContinuousLinearMap.opNorm_le_bound _ Cpos
    intro z
    have b:=speed (L.symm z)
    change ‖D (L.symm z)‖≤C*‖L (L.symm z)‖ at b
    rwa [L.apply_symm_apply] at b
  have physical:HasStrictFDerivAt (X ∘ B.symm) (D.comp (L.symm:ℂ→L[ℝ]ℂ)) (G p):=by
    rw [atG]
    exact (back.symm ▸ ystrict).comp _ inv
  let c:NNReal:=⟨C+1,by linarith⟩
  obtain ⟨W,nb,lip⟩:=physical.exists_lipschitzOnWith_of_nnnorm_lt c (by exact_mod_cast (show ‖D.comp (L.symm:ℂ→L[ℝ]ℂ)‖<C+1 by linarith))
  have target:G p∈B.target:=actual p pb ▸ B.map_source pb
  have back₀:B.symm (G p)=p:=actual p pb ▸ B.left_inv pb
  have nbU:B.symm ⁻¹' U∈𝓝 (G p):=(B.continuousAt_symm target).preimage_mem_nhds (back₀.symm ▸ op.mem_nhds pu)
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (inter_mem nb (inter_mem (B.open_target.mem_nhds target) nbU))
  have incl:ball (G p) r⊆B.target:=fun _ h=>(sub h).2.1
  let D₀:PhysicalProjectionInverseDisk G X U (C+1) p r:={
    sectionMap:=B.symm
    center:=back₀
    continuous:=B.symm.continuousOn.mono incl
    inside:=fun _ h=>(sub h).2.2
    rightInverse:=fun z h=>(actual _ (B.map_target (incl h))).trans (B.right_inv (incl h))
    speed:=fun y hy z hz=>lip.dist_le_mul _ (sub hy).1 _ (sub hz).1}
  refine ⟨r,rp,D₀,?_⟩
  filter_upwards [B.open_source.mem_nhds pb] with q hq
  change B.symm (G q)=q
  rw [actual q hq,B.left_inv hq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.expanding_complex_end_projection_has_locally_controlled_physical_inverses

