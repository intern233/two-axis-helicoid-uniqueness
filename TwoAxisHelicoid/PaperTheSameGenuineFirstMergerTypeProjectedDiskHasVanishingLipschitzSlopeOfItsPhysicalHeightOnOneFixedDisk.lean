import TwoAxisHelicoid.PaperPlanarImmersionJetsProvideUniformlyLipschitzInverseBranchesOnOneFixedClosedProjectionDisk
import TwoAxisHelicoid.PaperUniformControlOfTheProjectedFirstDerivativesOfOneFamilyOfChartsGivesMaterialInverseSectionsOnOneFixedClosedCentralDisk
import TwoAxisHelicoid.PaperPlanarityOfAnImmersedLimitDiskMakesItsCentralProjectedJetInvertibleAndProjectedSurjectivityOnActualMaterialChartsForcesTrueNormalTransversality
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace NNReal
/-- The same material sections have a vanishing Lipschitz bound for physical height on a fixed transverse disk. The affine tangent plane therefore survives a second magnification about small-height anchors. -/
theorem a_planar_immersed_limit_of_genuine_material_disks_has_a_single_fixed_transverse_projection_section_with_uniformly_vanishing_height_and_lipschitz_slope
    {s:PaperSurface}{N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){n:E3}(nu:‖n‖=1)
    {ι:Type*}{l:Filter ι}{a:ι→ℝ}(ap:∀i,0<a i){p:ι→s.carrier}{ψ:ι→ℂ→s.carrier}
    {R:ℝ}(rp:0<R){H:ℂ→Fin 3→ℝ}(an:AnalyticOnNhd ℝ H (ball 0 R))
    (zero:coordinateToEuclidean (H 0)=0)(inj:Injective (fderiv ℝ H 0))
    (flat:∀z∈ball 0 R,inner ℝ n (coordinateToEuclidean (H z))=0)
    (center:∀ᶠ i in l,ψ i 0=p i)
    (diff:∀i z,z∈ball 0 R→DifferentiableAt ℝ (fun w=>a i • s.position (ψ i w)) z)
    (lim:TendstoLocallyUniformlyOn (fun i w=>a i • s.position (ψ i w)) H l (ball 0 R))
    (dlim:TendstoLocallyUniformlyOn (fun i=>fderiv ℝ (fun w=>a i • s.position (ψ i w))) (fderiv ℝ H) l (ball 0 R)):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (q:s.carrier)=>a i • X q
    let P:=concentrationPlaneProjection nu
    ∃r:ℝ,0<r ∧ r<1 ∧ ∃φ:ι→ℂ→s.carrier,
      (∀ᶠ i in l,ContinuousOn (φ i) (closedBall 0 r) ∧ p i∈φ i '' ball 0 r ∧
        ∀z∈closedBall 0 r,P (Y i (φ i z))=z ∧ inner ℝ n (N (X (φ i z)))≠0) ∧
      (∀ε:ℝ,0<ε→∀ᶠ i in l,∀z∈closedBall 0 r,|inner ℝ n (Y i (φ i z))|<ε) ∧
      ∀ε:ℝ,0<ε→∀ᶠ i in l,∀z∈closedBall (0:ℂ) r,∀w∈closedBall (0:ℂ) r,|inner ℝ n (Y i (φ i z))-inner ℝ n (Y i (φ i w))|≤ε*dist z w := by
  classical
  intro X Y P
  let W:=fun i w=>a i • s.position (ψ i w)
  let Q:=P.comp coordinateToEuclidean
  let J:=fun i=>Q ∘ W i
  have z0: (0:ℂ)∈ball 0 R:=mem_ball_self rp
  have flat0:∀ᶠ z in 𝓝 (0:ℂ),inner ℝ n (coordinateToEuclidean (H z))=0 := by filter_upwards [isOpen_ball.mem_nhds z0] with z hz;exact flat z hz
  obtain ⟨E,eid⟩:=the_central_projected_differential_of_a_planar_immersed_limit_disk_is_a_linear_equivalence nu (an 0 z0).differentiableAt inj flat0
  have he:(E:ℂ→L[ℝ]ℂ)=Q.comp (fderiv ℝ H 0):=by rw [eid];rfl
  have jd(i:ι)(z:ℂ)(hz:z∈ball 0 R): HasFDerivAt (J i) (Q.comp (fderiv ℝ (W i) z)) z := Q.hasFDerivAt.comp z (diff i z hz).hasFDerivAt
  have jc:Tendsto (fun i=>J i 0) l (𝓝 0):=by
    have cv:=Q.continuous.continuousAt.tendsto.comp (lim.tendsto_at z0)
    change Tendsto (fun i=>Q (W i 0)) l (𝓝 (P (coordinateToEuclidean (H 0)))) at cv
    change Tendsto (fun i=>Q (W i 0)) l (𝓝 0)
    rwa [zero,map_zero] at cv
  have jet(ε:ℝ)(ep:0<ε):∃d:ℝ,0<d ∧ d<R ∧ ∀ᶠ i in l,∀z∈closedBall (0:ℂ) d,‖fderiv ℝ (J i) z-(E:ℂ→L[ℝ]ℂ)‖≤ε:=by
    let η:=ε/(4*(‖Q‖+1))
    have ηp:0<η:=by dsimp only [η];positivity
    have eq:η*(4*(‖Q‖+1))=ε:=div_mul_cancel₀ _ (by positivity)
    have ct:ContinuousAt (fderiv ℝ H) 0 := ((an 0 z0).contDiffAt (n:=2)).continuousAt_fderiv (by norm_num)
    obtain ⟨t,tp,small⟩:=Metric.eventually_nhds_iff.mp (ct (ball_mem_nhds _ ηp))
    let d:=min (t/2) (R/2)
    have dp:0<d:=lt_min (half_pos tp) (half_pos rp)
    have dR:d<R:=(min_le_right _ _).trans_lt (half_lt_self rp)
    have dt:d<t:=(min_le_left _ _).trans_lt (half_lt_self tp)
    have sub:closedBall (0:ℂ) d⊆ball 0 R:=closedBall_subset_ball dR
    have conv:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) d)).mp (dlim.mono sub)
    refine ⟨d,dp,dR,?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp conv η ηp] with i hit
    intro z hz
    have one:=hit z hz
    have two:=small (y:=z) (mem_ball.mp (closedBall_subset_ball dt hz))
    change dist (fderiv ℝ H z) (fderiv ℝ (W i) z)<η at one
    change dist (fderiv ℝ H z) (fderiv ℝ H 0)<η at two
    have close:‖fderiv ℝ (W i) z-fderiv ℝ H 0‖≤2*η:=by
      have h:=dist_triangle (fderiv ℝ (W i) z) (fderiv ℝ H z) (fderiv ℝ H 0)
      rw [dist_comm] at one;rw [←dist_eq_norm];linarith only [h,one,two]
    rw [(jd i z (sub hz)).fderiv,he]
    have ident:Q.comp (fderiv ℝ (W i) z)-Q.comp (fderiv ℝ H 0)=Q.comp (fderiv ℝ (W i) z-fderiv ℝ H 0):=by ext v;simp only [sub_apply,ContinuousLinearMap.comp_apply,map_sub]
    rw [ident]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith only [mul_le_mul_of_nonneg_left close (norm_nonneg Q),eq,ηp,mul_nonneg (norm_nonneg Q) ηp.le])
  obtain ⟨d,r,K,_,dR,rr,r1,all⟩:=planar_immersion_jets_have_uniformly_lipschitz_inverse_branches_on_a_fixed_closed_projection_disk rp jc (fun i z hz=>(jd i z hz).differentiableAt) jet
  let S:=closedBall (0:ℂ) d
  let B:=closedBall (0:ℂ) r
  let Good:=fun (i:ι)(g:ℂ→ℂ)=>LipschitzOnWith K g B ∧ J i 0∈ball 0 r ∧ g (J i 0)=0 ∧ ∀z∈B,g z∈S ∧ J i (g z)=z ∧ Surjective (fderiv ℝ (J i) (g z))
  let g:=fun i=>if h:∃v,Good i v then Classical.choose h else fun _=>0
  have gi:∀ᶠ i in l,Good i (g i):=all.mono (fun i h=>by change ∃v,Good i v at h;simpa only [g,dite_eq_left h] using Classical.choose_spec h)
  have sub:S⊆ball 0 R:=closedBall_subset_ball dR
  let φ:=fun i=>ψ i ∘ g i
  have py(i:ι)(z:ℂ):P (Y i (φ i z))=J i (g i z):=by simp only [φ,Function.comp_apply,J,Q,W,Y,X,ContinuousLinearMap.comp_apply,map_smul]
  refine ⟨r,rr,r1,φ,?_,?_,?_⟩
  · filter_upwards [gi,center] with i good pi
    have cψ:ContinuousOn (ψ i) S:=by
      intro z hz
      apply ContinuousAt.continuousWithinAt
      apply s.closedEmbedding.isEmbedding.isInducing.continuousAt_iff.mpr
      have vc:=((diff i z (sub hz)).continuousAt.const_smul (a i)⁻¹)
      change ContinuousAt (fun w=>(a i)⁻¹ • (a i • s.position (ψ i w))) z at vc
      change ContinuousAt (fun w=>s.position (ψ i w)) z
      simpa only [inv_smul_smul₀ (ap i).ne'] using vc
    refine ⟨cψ.comp good.1.continuousOn (fun z hz=>(good.2.2.2 z hz).1),⟨J i 0,good.2.1,?_⟩,?_⟩
    · change ψ i (g i (J i 0))=p i;rw [good.2.2.1,pi]
    intro z hz
    obtain ⟨inside,right,sur⟩:=good.2.2.2 z hz
    refine ⟨(py _ _).trans right,?_⟩
    apply a_surjective_projected_differential_on_a_genuine_material_parameter_forces_the_original_geometric_normal_to_be_transverse normal nu (ap i) (diff i _ (sub inside))
    rw [(jd i _ (sub inside)).fderiv] at sur
    exact sur
  · intro ε ep
    let hc: (Fin 3→ℝ)→L[ℝ]ℝ:=(innerSL ℝ n).comp coordinateToEuclidean
    let η:=ε/(‖hc‖+1)
    have ηp:0<η:=by dsimp only [η];positivity
    have ηeq:η*(‖hc‖+1)=ε:=div_mul_cancel₀ _ (by positivity)
    have rows:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) d)).mp (lim.mono sub)
    filter_upwards [gi,Metric.tendstoUniformlyOn_iff.mp rows η ηp] with i good hit
    intro z hz
    have mem:=(good.2.2.2 z hz).1
    have eq:hc (H (g i z))=0:=flat _ (sub mem)
    have near:=hit _ mem
    change dist (H (g i z)) (W i (g i z))<η at near
    rw [dist_comm,dist_eq_norm] at near
    have b:=hc.le_opNorm (W i (g i z)-H (g i z))
    rw [map_sub,eq,sub_zero,Real.norm_eq_abs] at b
    have id:hc (W i (g i z))=inner ℝ n (Y i (φ i z)):=by simp only [hc,W,Y,φ,X,Function.comp_apply,ContinuousLinearMap.comp_apply,map_smul,innerSL_apply_apply,real_inner_smul_right,smul_eq_mul]
    rw [←id]
    exact b.trans_lt (by nlinarith only [mul_le_mul_of_nonneg_left near.le (norm_nonneg hc),ηeq,ηp])
  · intro ε ep
    let hc:(Fin 3→ℝ)→L[ℝ]ℝ:=(innerSL ℝ n).comp coordinateToEuclidean
    let η:=ε/((‖hc‖+1)*((K:ℝ)+1))
    have ηp:0<η:=div_pos ep (by positivity)
    have ηeq:η*((‖hc‖+1)*((K:ℝ)+1))=ε:=div_mul_cancel₀ _ (by positivity)
    have rows:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) d)).mp (dlim.mono sub)
    filter_upwards [gi,Metric.tendstoUniformlyOn_iff.mp rows η ηp] with i good hit
    have dh(z:ℂ)(hz:z∈S):hc.comp (fderiv ℝ H z)=0:=by
      have germ:(hc ∘ H)=ᶠ[𝓝 z] (fun _=>0):=by filter_upwards [isOpen_ball.mem_nhds (sub hz)] with v hv;exact flat v hv
      have derivative:=hc.hasFDerivAt.comp z (an z (sub hz)).differentiableAt.hasFDerivAt
      exact derivative.fderiv.symm.trans (germ.fderiv_eq.trans (fderiv_const_apply ..))
    have small(z:ℂ)(hz:z∈S):‖fderiv ℝ (hc ∘ W i) z‖≤‖hc‖*η:=by
      rw [(hc.hasFDerivAt.comp z (diff i z (sub hz)).hasFDerivAt).fderiv]
      have h:hc.comp (fderiv ℝ (W i) z)=hc.comp (fderiv ℝ (W i) z-fderiv ℝ H z):=by
        rw [ContinuousLinearMap.comp_sub,dh z hz,sub_zero]
      rw [h]
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      exact mul_le_mul_of_nonneg_left (by rw [←dist_eq_norm,dist_comm];exact (hit _ hz).le) (norm_nonneg _)
    let κ:ℝ≥0:=⟨‖hc‖*η,mul_nonneg (norm_nonneg _) ηp.le⟩
    have hl:LipschitzOnWith κ (hc ∘ W i) S:=(convex_closedBall (0:ℂ) d).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ) (fun z hz=>hc.differentiableAt.comp z (diff i z (sub hz))) (fun z hz=>small z hz)
    intro z hz w hw
    have bnd:=hl.dist_le_mul _ (good.2.2.2 z hz).1 _ (good.2.2.2 w hw).1
    have lb:=good.1.dist_le_mul z hz w hw
    have identify(y:ℂ):hc (W i (g i y))=inner ℝ n (Y i (φ i y)):=by simp only [hc,W,Y,φ,X,Function.comp_apply,ContinuousLinearMap.comp_apply,map_smul,innerSL_apply_apply,real_inner_smul_right,smul_eq_mul]
    change dist (hc (W i (g i z))) (hc (W i (g i w)))≤(κ:ℝ)*dist (g i z) (g i w) at bnd
    rw [Real.dist_eq,identify,identify] at bnd
    apply bnd.trans
    calc (κ:ℝ)*dist (g i z) (g i w)≤(κ:ℝ)*((K:ℝ)*dist z w):=mul_le_mul_of_nonneg_left lb κ.coe_nonneg
         _≤ε*dist z w:=by
           rw [←mul_assoc];apply mul_le_mul_of_nonneg_right _ dist_nonneg
           change (‖hc‖*η)*(K:ℝ)≤ε
           nlinarith [mul_nonneg (norm_nonneg hc) ηp.le,mul_nonneg K.coe_nonneg ηp.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_planar_immersed_limit_of_genuine_material_disks_has_a_single_fixed_transverse_projection_section_with_uniformly_vanishing_height_and_lipschitz_slope
