import TwoAxisHelicoid.PaperFiniteCoverCauchy
import TwoAxisHelicoid.PaperLocalHopfRinowLengthBall
import TwoAxisHelicoid.PaperIntrinsicLengthBallThickening
import TwoAxisHelicoid.IntrinsicSurfaceMetric
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Pullback.Local
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Completeness
import TwoAxisHelicoid.LocalIsometryIntrinsicStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable {M N:Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [IsManifold 𝓘(ℝ,ℂ) ∞ N] [T2Space M] [T2Space N]


/-- Compactness of a single base ball suffices for the same lifted ball
under a Riemannian covering of an open neighborhood of that base ball. -/
theorem compact_base_ball_has_compact_intrinsic_ball_in_cover [PreconnectedSpace M] [PreconnectedSpace N]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) N) 
    {F:M→N} (smooth:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) {U:Set N}
    (inside:∀ z,F z∈U) (cover:IsCoveringMap (fun z:M=>(⟨F z,inside z⟩:U))) (p:M) {R:ℝ} (rn:0≤R)
    (baseCompact:IsCompact {q|riemannianEDistOf g (F p) q≤ENNReal.ofReal R})
    (room:{q|riemannianEDistOf g (F p) q≤ENNReal.ofReal R}⊆U):
    IsCompact {z|riemannianEDistOf (localPullMetric g F smooth) p z≤ENNReal.ofReal R} := by
  let I:=𝓘(ℝ,ℂ)
  let k:=localPullMetric (I:=I) (J:=I) g F smooth
  let _ : MetricSpace M:=intrinsicSurfaceMetric k
  let _ : MetricSpace N:=intrinsicSurfaceMetric g
  let _ : RiemannianBundle (TangentSpace I : M→Type _) := ⟨k.toRiemannianMetric⟩
  let _ : RiemannianBundle (TangentSpace I : N→Type _) := ⟨g.toRiemannianMetric⟩
  have enorm (p:N) (v:TangentSpace I p):‖v‖ₑ=ENNReal.ofReal (Real.sqrt (g.inner p v v)):=by
    rw [←ofReal_norm,norm_eq_sqrt_real_inner]
    rfl
  have small (x y:M) (r:ℝ) (near:dist x y<r):∃ K:Set M,IsPreconnected K ∧ x∈K ∧ y∈K ∧
      ∀ z∈K,dist (F x) (F z)<r := by
    have rp:0<r:=(dist_nonneg).trans_lt near
    have bd:Manifold.riemannianEDist I x y<ENNReal.ofReal r:=by
      change edist x y<ENNReal.ofReal r
      rwa [edist_dist,ENNReal.ofReal_lt_ofReal_iff rp]
    obtain ⟨γ,left,right,sc,len⟩:=Manifold.exists_lt_of_riemannianEDist_lt bd
    refine ⟨γ '' Icc 0 1,isPreconnected_Icc.image γ sc.continuousOn,
      ⟨0,⟨le_rfl,zero_le_one⟩,left⟩,⟨1,⟨zero_le_one,le_rfl⟩,right⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have st:=sc.mono (Icc_subset_Icc le_rfl ht.2)
    have path:ContMDiffOn 𝓘(ℝ,ℝ) I 1 (F ∘ γ) (Icc 0 t):=
      (smooth.contMDiff.of_le (by simp)).comp_contMDiffOn st
    have upper:=Manifold.riemannianEDist_le_pathELength path (congrArg F left) rfl ht.1
    rw [localPull_pathLen g enorm F smooth st] at upper
    have total:=upper.trans_lt ((Manifold.pathELength_mono (I:=I) (γ:=γ) le_rfl ht.2).trans_lt len)
    change edist (F x) (F (γ t))<ENNReal.ofReal r at total
    rwa [edist_dist,ENNReal.ofReal_lt_ofReal_iff rp] at total

  have contraction:LipschitzWith 1 F:=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul]
    by_contra! gt
    let r:=(dist x y+dist (F x) (F y))/2
    obtain ⟨_,_,_,mem,close⟩:=small x y r (by dsimp [r];linarith)
    have last:=close y mem
    dsimp [r] at last
    linarith
  let toU:=fun z:M=>(⟨F z,inside z⟩:U)
  let _ : LocallyCompactSpace M:=ChartedSpace.locallyCompactSpace ℂ _
  rw [←intrinsicSurfaceMetric_closedBall k p rn]
  apply local_compact_length_ball_of_complete_radii p rn (fun r hr δ hd=>intrinsic_closed_ball_small_thickening k p hr hd)
  intro r _hr rR
  apply completeSpace_coe_iff_isComplete.mp
  apply Metric.complete_of_cauchySeq_tendsto
  intro s cs
  let z:=fun j:ℕ=>(s j).val
  have cz:CauchySeq z:=uniformContinuous_subtype_val.comp_cauchySeq cs
  have baseball:∀ j,F (z j)∈closedBall (F p) R:=fun j=>
    (contraction.dist_le_mul (z j) p).trans (by simpa only [NNReal.coe_one,one_mul] using ((s j).property.trans rR))
  have ck:IsCompact (closedBall (F p) R):=by rwa [intrinsicSurfaceMetric_closedBall g (F p) rn]
  obtain ⟨q,_hq,lim⟩:=ck.isComplete _ (contraction.uniformContinuous.comp_cauchySeq cz)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall baseball)))
  have inball:q∈closedBall (F p) R:=isClosed_closedBall.mem_of_tendsto lim (.of_forall baseball)
  have inU:q∈U:=room ((intrinsicSurfaceMetric_closedBall g (F p) rn) ▸ inball)
  have conv:Tendsto (toU ∘ z) atTop (𝓝 ⟨q,inU⟩):=tendsto_subtype_rng.mpr lim
  obtain ⟨w,wl⟩:=covering_cauchy_converges_when_projection_converges toU cover small cz conv
  have wb:w∈closedBall p r:=isClosed_closedBall.mem_of_tendsto wl (.of_forall fun j=>(s j).property)
  exact ⟨⟨w,wb⟩,tendsto_subtype_rng.mpr wl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_base_ball_has_compact_intrinsic_ball_in_cover
