import TwoAxisHelicoid.PaperEveryAffinePlaneMeetsAProperConformalWindowAtAnActualPoint
import TwoAxisHelicoid.PaperRawPhysicalCollarHarmonicity
import TwoAxisHelicoid.PaperGenuineLogarithmicCollarPatch
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Every prescribed original ideal point of a nondegenerate annular end
is approached, arbitrarily far out, by actual samples on each fixed
affine plane. This is an exact unscaled height statement. -/
theorem every_true_round_ideal_angle_has_arbitrarily_far_material_on_each_exact_affine_plane
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rR:r<R)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀ K : Set M, IsCompact K → ∃ t > r, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < t → d.symm z ∉ K)
    (u:ℂ)(hu:‖u‖=r)(V:Set ℂ)(nv:V∈𝓝 u)(t B:ℝ)(rt:r<t)(U:E3≃ₗᵢ[ℝ]E3)(v:E3):
    ∃q:s.carrier,j q∈d.source ∧ d (j q)∈V ∧ ‖d (j q)‖<t ∧ B<‖coordinateToEuclidean (s.position q)‖ ∧
      (U (coordinateToEuclidean (s.position q))-v) 2=0:=by
  let _:=S
  let _:=hS.1
  have cm:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  obtain ⟨tB,rB,big⟩:=cofinal (Subtype.val ⁻¹' closedBall (0:E3) B)
    (cm.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
  let W:=V∩{z:ℂ|‖z‖< min t tB}
  have near:W∈𝓝 u:=inter_mem nv ((isOpen_lt continuous_norm continuous_const).mem_nhds (hu.trans_lt (lt_min rt rB)))
  obtain ⟨e,A,ap,ae,inv,window⟩:=genuine_logarithmic_collar_window rp rR ad target hu near
  let X:ℂ→E3:=fun z=>e.symm z
  obtain ⟨_,_,_,_,_,conf,_⟩:=raw_dirichlet_parameter s hs j jp normal hS e ae
  have hv:=original_holomorphic_parameter_has_harmonic_physical_position ⟨s,hs⟩ normal hS e ae
  have win(z:ℂ)(xr:z.re∈Ioc (0:ℝ) (A/2))(yi:z.im∈Icc (-(A/2)) (A/2)):
      z∈e.target ∧ u*Complex.exp z∈W ∧ u*Complex.exp z∈d.target:=by
    apply window z ⟨xr.1,xr.2.trans_lt (half_lt_self ap)⟩
    exact abs_le.mpr ⟨by linarith [yi.1],by linarith [yi.2]⟩
  have escape (B:ℝ):∃δ>0,∀z:ℂ,0<z.re→z.re<δ→z.im∈Icc (-A/2) (A/2)→B<‖X z‖:=by
    obtain ⟨h,rh,far⟩:=cofinal (Subtype.val ⁻¹' closedBall (0:E3) B)
      (cm.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
    have lim:Continuous (fun x:ℝ=>r*Real.exp x):=continuous_const.mul Real.continuous_exp
    obtain ⟨δ,δp,small⟩:=Metric.mem_nhds_iff.mp
      (lim.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show r*Real.exp 0<h by simpa using rh)))
    refine ⟨δ,δp,?_⟩
    intro z xp xt _
    have law:‖u*Complex.exp z‖=r*Real.exp z.re:=by rw [norm_mul,hu,Complex.norm_exp]
    have low:r<‖u*Complex.exp z‖:=by rw [law];simpa using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr xp) rp
    have high:‖u*Complex.exp z‖<h:=by rw [law];apply small;rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos xp];exact xt
    change B<‖((e.symm z):E3)‖
    rw [inv]
    exact lt_of_not_ge (fun le=>far _ low high (mem_closedBall_zero_iff.mpr le))
  obtain ⟨z,zr,zi,height⟩:=proper_harmonic_conformal_window_takes_each_exact_physical_height (half_pos ap) X
    (fun z xr yi=>hv z (win z xr yi).1) (fun z xr yi=>conf z (win z xr yi).1) (by
      intro b;obtain ⟨δ,dp,all⟩:=escape b
      exact ⟨δ,dp,fun z xr _ yi=>all z xr.1 xr.2 ⟨by linarith [yi.1],yi.2.le⟩⟩) U v
  have here:=win z zr zi
  let q:=j.symm (e.symm z)
  have jq:j q=d.symm (u*Complex.exp z):=(j.apply_symm_apply _).trans (inv z)
  have label:d (j q)=u*Complex.exp z:=jq ▸ d.right_inv here.2.2
  have loc:=d.map_target here.2.2
  have bounds:=((Set.ext_iff.mp target _).mp here.2.2).1
  have hp:coordinateToEuclidean (s.position q)=X z:=(jp q).symm.trans (congrArg Subtype.val (j.apply_symm_apply _))
  refine ⟨q,jq ▸ loc,label ▸ here.2.1.1,label ▸ (lt_min_iff.mp here.2.1.2).1,?_,hp ▸ height⟩
  rw [←jp,jq]
  exact lt_of_not_ge fun le=>big _ bounds (lt_min_iff.mp here.2.1.2).2 (mem_closedBall_zero_iff.mpr le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_round_ideal_angle_has_arbitrarily_far_material_on_each_exact_affine_plane
