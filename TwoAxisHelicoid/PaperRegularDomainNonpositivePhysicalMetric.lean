import TwoAxisHelicoid.PaperCompleteWeightedPositiveDomain
import TwoAxisHelicoid.PaperCompactCoreChartWeight
import TwoAxisHelicoid.PaperWeightedCurvatureAtOpenChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Complex Manifold Bundle Laplacian InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The relatively compact regular superlevel domain of a conformally
immersed minimal surface admits a complete metric of nonpositive Gaussian
curvature. The coefficient of squared position, the metric, and its
curvature sign are all constructed on that same domain. -/
theorem regular_domain_has_complete_nonpositive_physical_metric
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T3Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
    (X:M→E3) (sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X)
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (physical:∀ p v w,g.inner p v w=
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p w))
    (geom:∀ p z,z∈(chartAt ℂ p).target →
      let Y:=X ∘ (chartAt ℂ p).symm
      HarmonicAt Y z ∧ (⟪fderiv ℝ Y z 1,fderiv ℝ Y z I⟫=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖) ∧
      Injective (fderiv ℝ Y z))
    (ρ:M→ℝ) (sr:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ ρ) (U:TopologicalSpace.Opens M)
    (pos:∀ q:M,q∈U ↔ 0<ρ q) (ck:IsCompact (closure (U:Set M)))
    (reg:∀ q,ρ q=0→mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ) ρ q≠0) :
    letI:LocallyCompactSpace U:=U.isOpen.locallyCompactSpace
    ∃ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) U,DifferentialGeometry.RiemannianMetricComplete k ∧
      ∀ q:U,surfaceGaussianCurvature k q≤0 := by
  let :LocallyCompactSpace U:=U.isOpen.locallyCompactSpace
  obtain ⟨b,_,charts⟩:=compact_core_uniform_chart_weight sx sr reg (chartAt ℂ) (mem_chart_source ℂ)
    (fun p=>IsManifold.chart_mem_maximalAtlas _) (fun p z hz=>(geom p z hz).2.2) ck
  let H:=fun p=>b*‖X p‖^2
  have sh:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ H:=contMDiff_const.mul ((contDiff_norm_sq ℝ).contMDiff.comp sx)
  obtain ⟨k,full,coef⟩:=complete_exponentially_weighted_positive_domain g sr sh U pos ck
  refine ⟨k,full,?_⟩
  let Z:=X ∘ ((↑):U→M)
  let W:=fun q:U=>H q-Real.log (ρ q)
  have sz:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ Z:=sx.comp contMDiff_subtype_val
  have sw:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ W:=by
    apply (sh.comp contMDiff_subtype_val).sub
    intro q
    exact (Real.contDiffAt_log.mpr ((pos q).mp q.2).ne').contMDiffAt.comp q ((sr.comp contMDiff_subtype_val) q)
  have form(q:U)(v w:TangentSpace 𝓘(ℝ,ℂ) q):k.inner q v w=Real.exp (2*W q)*
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) Z q v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) Z q w):=by
    have dz:=mfderiv_comp q ((sx q).mdifferentiableAt (by simp)) ((contMDiff_subtype_val (U:=U) (n:=∞)).mdifferentiableAt (by simp))
    have dh(t:TangentSpace 𝓘(ℝ,ℂ) q):mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) Z q t=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q t:=by
      rw [show mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) Z q=_ from dz,ContinuousLinearMap.comp_apply,mfderiv_subtype_val_apply]
    rw [coef,SmoothRiemannianMetric.restrictOpen_inner]
    erw [physical (q:M) v w,dh v,dh w]
    change _=Real.exp (2*(H q-Real.log (ρ q)))*_
    rw [mul_sub,Real.exp_sub,two_mul (Real.log _),Real.exp_add,Real.exp_log ((pos q).mp q.2),sq]
  intro q
  obtain ⟨p,D,src,point,tar,estimate⟩:=charts q (subset_closure q.2)
  let e:=chartAt ℂ p
  let G:=e.subtypeRestr (s:=U) ⟨q⟩
  have mg:G∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ U:=
    StructureGroupoid.subtypeRestr_mem_maximalAtlas (chart_mem_atlas ℂ p) ⟨q⟩
  let Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ U ∞:=
    {toPartialEquiv:=G.symm.toPartialEquiv,open_source:=G.open_target,open_target:=G.open_source,
     contMDiffOn_toFun:=contMDiffOn_symm_of_mem_maximalAtlas mg,contMDiffOn_invFun:=contMDiffOn_of_mem_maximalAtlas mg}
  let O:TopologicalSpace.Opens ℂ:=⟨G.target∩(D:Set ℂ),G.open_target.inter D.isOpen⟩
  let z:O:=⟨e q, e.map_subtype_source ⟨q⟩ src,point⟩
  have ep:Φ (z:ℂ)=q:=G.left_inv (by rw [show G.source=Subtype.val ⁻¹' e.source from e.subtypeRestr_source ⟨q⟩]; exact src)
  have germ(t:ℂ)(ht:t∈O):(fun w=>(Φ w:M))=ᶠ[𝓝 t] e.symm:=by
    filter_upwards [O.isOpen.mem_nhds ht] with w hw
    exact e.subtypeRestr_symm_apply ⟨q⟩ hw.1
  have data(t:ℂ)(ht:t∈O):HarmonicAt (Z ∘ Φ) t ∧
      (⟪fderiv ℝ (Z ∘ Φ) t 1,fderiv ℝ (Z ∘ Φ) t I⟫=0 ∧ ‖fderiv ℝ (Z ∘ Φ) t 1‖=‖fderiv ℝ (Z ∘ Φ) t I‖) ∧
      Injective (fderiv ℝ (Z ∘ Φ) t):=by
    have eq:(Z ∘ Φ)=ᶠ[𝓝 t] X ∘ e.symm:=(germ t ht).fun_comp X
    have a:=geom p t (tar ht.2)
    exact ⟨(harmonicAt_congr_nhds eq).mpr a.1,eq.fderiv_eq (𝕜:=ℝ) ▸ a.2⟩
  rw [←ep]
  apply weighted_curvature_at_physical_open_chart Z sz W sw k form Φ O (fun _ h=>h.1)
    (fun t h=>(data t h).1) (fun t h=>(data t h).2.1) (fun t h=>(data t h).2.2) _ z
  intro t ht
  have eq:=germ t ht
  have tt:0<ρ (e.symm t):=eq.self_of_nhds ▸ (pos (Φ t)).mp (Φ t).2
  let Y:=X ∘ e.symm
  let u:=ρ ∘ e.symm
  have sc:ContDiffAt ℝ 2 u t:=(((sr (e.symm t)).comp t
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) (tar ht.2))).contDiffAt).of_le (by simp)
  have L:=physical_domain_weight_subharmonic (X:=Y) (ρ:=u) (geom p t (tar ht.2)).1
    (geom p t (tar ht.2)).2.1 sc tt (estimate t ht.2 tt)
  have weq:(W ∘ Φ)=ᶠ[𝓝 t] (fun w=>b*‖Y w‖^2-Real.log (u w)):=eq.fun_comp (fun a=>H a-Real.log (ρ a))
  rwa [(laplacian_congr_nhds weq).self_of_nhds]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_domain_has_complete_nonpositive_physical_metric
