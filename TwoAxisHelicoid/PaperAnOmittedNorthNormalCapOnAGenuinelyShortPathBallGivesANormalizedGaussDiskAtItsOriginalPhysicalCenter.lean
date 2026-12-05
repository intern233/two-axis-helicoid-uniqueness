import TwoAxisHelicoid.PaperAnInverseDiskOnTheOriginalPhysicalScaleOnlyNeedsNormalControlOnTheClosureOfAShortMaterialPathBall
import TwoAxisHelicoid.PaperSeparatedOriginalSamplesYieldTwoDisjointControlledIntrinsicBlowupCores
import TwoAxisHelicoid.PaperAUniformlyExpandingEndPrimitiveHasLocalInverseChartsWithControlledOriginalPhysicalSpeed
import TwoAxisHelicoid.PaperAContinuousMaterialInverseOfTheTrueHorizontalMinusPrimitiveIsAGenuineNormalizedFiniteGaussChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- A fixed compact core works for every north-cap threshold and every
material center. The horizontal-minus coordinate yields a holomorphic
disk on the physical length scale throughout any such cap-free ball. -/
theorem a_single_normal_cap_omitted_along_all_short_material_paths_produces_a_comparable_gauss_disk_at_the_seed
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S):
    ∃K:Set M,IsCompact K ∧ ∀(p:M)(c₀ c R:ℝ),c₀<c → c<1 → 0<R →
    (∀q:M,dist (q:E3) (p:E3)≤2*((1-c)⁻¹+1)*R → q∉K) →
    (∀q:M,HasShortPhysicalPath (Subtype.val:M→E3) p q (((1-c)⁻¹+1)*R) → (N (q:E3)) 2≤c₀) →
    ∃(b:ℂ)(F:ℂ→M),F b=p ∧ ContinuousOn F (ball b R) ∧
      let g:=fun z=>stereoGauss (N (F z:E3))
      AnalyticOnNhd ℂ g (ball b R) ∧ ∀z∈ball b R,
        (N (F z:E3)) 2≤c ∧ HasFDerivAt (fun w=>WithLp.ofLp (F w:E3))
          (nullRealDerivative (finiteGaussTriple (g z) 1)) z:=by
  let _:=S
  let _:=hS.1
  obtain ⟨K,ck,W,real,forms⟩:=actual_end_primitives_for_prescribed_induced_structure raw normal hS
  refine ⟨K,ck,?_⟩
  intro p c₀ c R margin cp rp data capOn
  obtain ⟨s,hs⟩:=raw
  have cm:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  let X:M→E3:=Subtype.val
  have pr:IsProperMap X:=cm.isClosedEmbedding_subtypeVal.isProperMap
  let H:=fun q=>W 0 q-I*W 1 q
  have hol (q:M) (out:q∉K):ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω H q:=
    (forms 0 q out).1.sub (contMDiffAt_const.mul (forms 1 q out).1)
  let C:ℝ:=(1-c)⁻¹+1
  have inv:0≤(1-c)⁻¹:=inv_nonneg.mpr (sub_pos.mpr cp).le
  have positive:0<C:=by dsimp [C];linarith
  let V:=X ⁻¹' closedBall (X p) (2*C*R)
  let region:=X ⁻¹' ball (X p) (2*C*R)
  let obs:=fun q:M=>(N (q:E3)) 2
  have nc:Continuous (fun q:M=>N (q:E3)):=continuousOn_iff_continuous_domRestrict.mp normal.continuous
  have oc:Continuous obs:=(_root_.PiLp.continuous_apply 2 _ 2).comp nc
  let U:=region∩{q|obs q<c}
  have cl:IsClosed V:=isClosed_closedBall.preimage pr.continuous
  have opR:IsOpen region:=isOpen_ball.preimage pr.continuous
  have op:IsOpen U:=opR.inter (isOpen_lt oc continuous_const)
  have incl:U⊆V:=fun _ h=>ball_subset_closedBall h.1
  have info(q:M)(h:q∈U):q∉K ∧ (N (q:E3)) 2≤c:=⟨data q (mem_closedBall.mp (incl h)),h.2.le⟩
  have cont:ContinuousOn H V:=fun q h=>(hol q (data q (mem_closedBall.mp h))).continuousAt.continuousWithinAt
  let w:C(V,ℂ):=⟨_,continuousOn_iff_continuous_domRestrict.mp cont⟩
  obtain ⟨G,agree⟩:=w.exists_restrict_eq cl
  have same(q:M)(h:q∈V):G q=H q:=DFunLike.congr_fun agree ⟨q,h⟩
  have disks(q:M)(hq:q∈U):
      (∃b:OpenPartialHomeomorph M ℂ,q∈b.source ∧ EqOn G b b.source) ∧
      ∃r>0,∃D:PhysicalProjectionInverseDisk G X U C q r,∀ᶠ y in 𝓝 q,D.sectionMap (G y)=y:=by
    have qk:= (info q hq).1
    let e:=chartAt ℂ q
    have ep:q∈e.source:=mem_chart_source ℂ q
    have ev:e q∈e.target:=e.map_source ep
    have eh:e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M:=IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ q)
    have cap:(N (e.symm (e q):E3)) 2≤c:=by rw [e.left_inv ep];exact (info q hq).2
    obtain ⟨smooth,inj,bound⟩:=a_north_cap_bound_controls_the_physical_chart_derivative_by_the_horizontal_minus ⟨s,hs⟩ normal hS e eh (e q) ev c cp cap
    let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ e.symm
    let L:=nullHorizontalMinus (immersionComplexCoefficient Y (e q))
    have d:HasDerivAt (H ∘ e.symm) L (e q):=(forms 0 q qk).2.sub ((forms 1 q qk).2.const_mul I)
    have pw:∀v:ℂ,fderiv ℝ (H ∘ e.symm) (e q) v=v*L:=fun v=>congrArg (fun T:ℂ→L[ℝ]ℂ=>T v) (d.hasFDerivAt.restrictScalars ℝ).fderiv
    have hcomp:ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω (H ∘ e.symm) (e q):=(e.left_inv ep ▸ hol q qk).comp _ (contMDiffAt_symm_of_mem_maximalAtlas eh ev)
    have cd:ContDiffAt ℝ 1 (H ∘ e.symm) (e q):=(contMDiffAt_iff_contDiffAt.mp hcomp).restrict_scalars ℝ |>.of_le (by simp)
    have near:(G ∘ e.symm)=ᶠ[𝓝 (e q)] H ∘ e.symm:=by
      have hit:e.symm (e q)∈U:=by rwa [e.left_inv ep]
      filter_upwards [(e.continuousAt_symm ev).eventually (op.mem_nhds hit)] with z hz
      exact same _ (incl hz)
    apply expanding_complex_end_projection_has_locally_controlled_physical_inverses X G e ep op hq inv smooth inj (cd.congr_of_eventuallyEq near)
    intro v
    rw [near.fderiv_eq (𝕜:=ℝ),pw,mul_comm v L]
    exact bound v
  let reach: Set M:={q|HasShortPhysicalPath X p q (C*R)}
  let innerBall:=X ⁻¹' closedBall (X p) (C*R)
  have radii:C*R<2*C*R:=by nlinarith only [mul_pos positive rp]
  have close:closure reach⊆innerBall:=closure_minimal (fun q h=>mem_closedBall.mpr (show HasShortPhysicalPath X p q (C*R) from h).dist_le) (isClosed_closedBall.preimage pr.continuous)
  have below:closure reach⊆{q|obs q≤c₀}:=closure_minimal (fun q h=>capOn q h) (isClosed_le oc continuous_const)
  have good:IsCompact (closure reach):=(pr.isCompact_preimage (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure close
  have inclK:closure reach⊆U:=fun q h=>⟨(show dist (X q) (X p)≤C*R from close h).trans_lt radii,(below h).trans_lt margin⟩
  have start:p∈reach:=HasShortPhysicalPath.stationary X p (mul_nonneg positive.le rp.le)
  obtain ⟨F,cf,center,rest⟩:=the_inverse_on_a_whole_projected_disk_can_be_guarded_by_points_reached_by_short_actual_material_paths
    X G G.continuous (local_homeomorph_on_open_domain op (IsLocalHomeomorphOn.mk _ _ fun q h=>(disks q h).1)) p positive.le rp
    (inclK (subset_closure start)) good inclK (fun _ _ path=>subset_closure path) (fun q h=>(disks q h).2)
  have facts(z:ℂ)(hz:z∈ball (G p) R):F z∉K ∧ W 0 (F z)-I*W 1 (F z)=z ∧ (N (F z:E3)) 2<1:=by
    have h:=rest z hz
    exact ⟨(info _ h.1).1,(same _ (incl h.1)).symm.trans h.2,(info _ h.1).2.trans_lt cp⟩
  have chart:=any_continuous_material_section_of_the_original_horizontal_minus_primitive_is_a_normalized_holomorphic_gauss_chart
    ⟨s,hs⟩ normal hS K W real (fun k q h=>(forms k q h).2) _ isOpen_ball F cf facts
  exact ⟨G p,F,center,cf,chart.1,fun z hz=>⟨(info _ (rest z hz).1).2,chart.2 z hz⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_normal_cap_omitted_along_all_short_material_paths_produces_a_comparable_gauss_disk_at_the_seed
