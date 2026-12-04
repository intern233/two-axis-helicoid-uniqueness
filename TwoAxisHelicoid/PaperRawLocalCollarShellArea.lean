import TwoAxisHelicoid.PaperGenuineLogarithmicCollarPatch
import TwoAxisHelicoid.PaperEveryAngularPatchShellDensity
import TwoAxisHelicoid.PaperActualConformalParameterAreaIdentity
import TwoAxisHelicoid.PaperRawDirichletParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder RealInnerProductSpace

/-- Every angular neighborhood of every ideal point of the original
finite-modulus conformal collar has divergent normalized physical area
in every fixed-ratio shell. This uses the true surface area on the
given carrier, with the angular restriction retained inside the shell. -/
theorem actual_fixed_collar_has_divergent_area_in_every_angular_patch (s:PaperSurface)
    {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM) (jp:∀q,(j q).val=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) :
    letI:=S
    ∀ (d : OpenPartialHomeomorph M ℂ) (r R : ℝ), 0 < r → r < R → d ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
      d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} → (∀ K : Set M, IsCompact K → ∃ t > r, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < t → d.symm z ∉ K) →
      ∀ u : ℂ, ‖u‖ = r → ∀ V ∈ 𝓝 u, ∀ t : ℝ, 1 < t → ∀ C : ℝ, ∀ᶠ H : ℝ in atTop,ENNReal.ofReal (C*H^2) <
        s.physicalRiemannianArea {q|j q∈d.source ∧ d (j q)∈V ∧
          ‖coordinateToEuclidean (s.position q)‖∈Icc H (t*H)} := by
  let _:=S
  let _:=hS.1
  intro d r R rp rR ad target cofinal u hu V nv t th C
  obtain ⟨e,A,ap,ae,inv,window⟩:=genuine_logarithmic_collar_window rp rR ad target hu nv
  obtain ⟨Φ,pr,dom,sm,ij,conf,_⟩:=raw_dirichlet_parameter s hs j jp normal hS e ae
  let U:=((Ioo 0 A) ×ℂ (Icc (-A/2) (A/2)))
  have win (z:ℂ) (hz:z∈U) : z∈e.target ∧ u*Complex.exp z∈V ∧ u*Complex.exp z∈d.target := by
    apply window z hz.1
    exact abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have sub:U⊆e.target:=fun z hz=>(win z hz).1
  let X:ℂ→E3:=fun z=>(e.symm z).val
  let D:ℂ→E3:=fun z=>fderiv ℝ X z 1
  have phys:(coordinateToEuclidean ∘ s.position) ∘ Φ = X := by
    funext z
    change coordinateToEuclidean (s.position (Φ z))=(e.symm z).val
    rw [←jp,pr]
    exact congrArg Subtype.val (j.apply_symm_apply _)
  have cX:ContinuousOn X U:=sm.continuousOn.mono sub
  have cD:ContinuousOn D U:=(sm.continuousOn_fderiv_of_isOpen e.open_target (by simp)).clm_apply continuousOn_const |>.mono sub
  have mD:Measurable D:=measurable_fderiv_apply_const ℝ X (1:ℂ)
  have der (y:ℝ) (hy:y∈Icc (-A/2) (A/2)) (x:ℝ) (hx:x∈Ioo 0 A) :
      HasDerivAt (fun z:ℝ=>X ⟨z,y⟩) (D ⟨x,y⟩) x := by
    let z:ℂ:=⟨x,y⟩
    have zt:=sub (show z∈U from ⟨hx,hy⟩)
    have dx:DifferentiableAt ℝ X z:=(sm.contDiffAt (e.open_target.mem_nhds zt)).differentiableAt (by simp)
    have lift:HasDerivAt (fun w:ℝ=>(⟨w,y⟩:ℂ)) (1:ℂ) x:=by
      have eq:(fun w:ℝ=>(⟨w,y⟩:ℂ))=fun w:ℝ=>(w:ℂ)+(y:ℂ)*I:=by funext w;exact (Complex.re_add_im ⟨w,y⟩).symm
      rw [eq]
      exact (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=x)).add_const _
    exact dx.hasFDerivAt.comp_hasDerivAt x lift
  have cm:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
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
  have growth:=every_angular_strip_has_divergent_shell_energy X D ap (show -A/2<A/2 by linarith) cX cD mD der escape th C
  filter_upwards [growth] with H big
  let B:={z∈U|‖X z‖∈Icc H (t*H)}
  have mU:MeasurableSet U:=Complex.measurableEquivRealProd.measurable (measurableSet_Ioo.prod measurableSet_Icc)
  have mB:MeasurableSet B:=by
    let B':Set e.target:={w|w.val∈U ∧ ‖X w.val‖∈Icc H (t*H)}
    have me:MeasurableSet B':=(mU.preimage continuous_subtype_val.measurable).inter
      (measurableSet_Icc.preimage (continuousOn_iff_continuous_domRestrict.mp sm.continuousOn).norm.measurable)
    have same:B=Subtype.val '' B':=by
      ext z;constructor
      · intro hz;exact ⟨⟨z,sub hz.1⟩,hz,rfl⟩
      · rintro ⟨w,hw,rfl⟩;exact hw
    rw [same]
    exact e.open_target.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr me
  have src:B⊆Φ.source:=fun z hz=>dom.symm ▸ sub hz.1
  have identity:=actual_conformal_parameter_area_identity s Φ mB src X phys (fun z hz=>conf z (sub hz.1))
  apply lt_of_lt_of_le big
  change (∫⁻z in B,ENNReal.ofReal (‖fderiv ℝ X z 1‖^2))≤_
  rw [←identity]
  apply measure_mono
  rintro _ ⟨z,hz,rfl⟩
  have jj:j (Φ z)=e.symm z:=by rw [pr];exact j.apply_symm_apply _
  have wj:=win z hz.1
  refine ⟨?_,?_,?_⟩
  · rw [jj,inv];exact d.map_target wj.2.2
  · rw [jj,inv,d.right_inv wj.2.2];exact wj.2.1
  · rw [←jp,jj];exact hz.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_fixed_collar_has_divergent_area_in_every_angular_patch

