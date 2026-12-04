import TwoAxisHelicoid.PaperRadialDistancePhysicalPaths
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.CurveSpeedCalculus
import TwoAxisHelicoid.FiniteExponentialDistance

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Manifold Topology Bundle MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold ENNReal NNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

set_option backward.isDefEq.respectTransparency false in
/-- A single near-minimizing path lies in a compact parameter set, so
compact-wise eventual metric speed comparison already transfers
its endpoint distance on the same index filter. -/
theorem eventual_distance_comparison_along_a_near_minimizer
    {ι M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (l:Filter ι) (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (h:ι→SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (F:ι→ℂ→M) (C:ℝ≥0)
    (ctl:∀ K:Set ℂ,IsCompact K → ∀ᶠ j in l,∀ z∈K,
      ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 (F j) z ∧ ∀v:ℂ,
      Real.sqrt ((h j).inner (F j z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F j) z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F j) z v))≤
        C*Real.sqrt (g.inner z v v))
    {p q:ℂ} {R:ℝ≥0} (near:riemannianEDistOf g p q<R):
    ∀ᶠ j in l,riemannianEDistOf (h j) (F j p) (F j q)≤(C:ℝ≥0∞)*R := by
  let _:RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):ℂ→Type _) :=⟨g.toRiemannianMetric⟩
  obtain ⟨γ,g0,g1,sm,short,_,_⟩:=Manifold.exists_lt_locally_constant_of_riemannianEDist_lt
    (show Manifold.riemannianEDist 𝓘(ℝ,ℂ) p q<R from near) (zero_lt_one : (0:ℝ)<1)
  let K:=γ '' Icc 0 1
  have kc:IsCompact K:=isCompact_Icc.image sm.continuous
  have image(t:ℝ)(ht:t∈Icc 0 1):γ t∈K:=mem_image_of_mem _ ht
  have short':riemannianCurveELength g γ 0 1≤R:=by
    rw [riemannianCurveELength_eq_pathELength];exact short.le
  filter_upwards [ctl K kc] with j hj
  let _:RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):M→Type _) :=⟨(h j).toRiemannianMetric⟩
  have comp:ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 (F j ∘γ) (Icc 0 1):=
    fun t ht=>((hj _ (image t ht)).1.comp t (sm t)).contMDiffWithinAt
  have dist:riemannianEDistOf (h j) (F j p) (F j q)≤riemannianCurveELength (h j) (F j ∘γ) 0 1:=by
    rw [riemannianCurveELength_eq_pathELength]
    exact Manifold.riemannianEDist_le_pathELength comp (congrArg (F j) g0) (congrArg (F j) g1) zero_le_one
  apply dist.trans
  apply le_trans _ (mul_le_mul_right short' (C:ℝ≥0∞))
  unfold riemannianCurveELength
  rw [←lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have pt:=hj _ (image t ht)
  have chain:=mfderiv_comp t (pt.1.mdifferentiableAt (by simp)) ((sm t).mdifferentiableAt (by simp))
  have atOne:=DFunLike.congr_fun chain (1:ℝ)
  have bound:riemannianCurveSpeed (h j) (F j ∘ γ) t≤(C:ℝ)*riemannianCurveSpeed g γ t:=by
    unfold riemannianCurveSpeed
    rw [atOne]
    exact pt.2 _
  apply (ENNReal.ofReal_le_ofReal bound).trans_eq
  exact (ENNReal.ofReal_mul C.2).trans (congrArg (fun x:ℝ≥0∞=>x*ENNReal.ofReal (riemannianCurveSpeed g γ t)) (show ENNReal.ofReal (C:ℝ)=(C:ℝ≥0∞) from ENNReal.ofReal_coe_nnreal))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.eventual_distance_comparison_along_a_near_minimizer
