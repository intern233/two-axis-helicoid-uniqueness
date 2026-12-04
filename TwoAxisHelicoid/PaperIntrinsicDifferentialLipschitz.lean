import TwoAxisHelicoid.PaperCompactWiseRadialDistanceComparison
import TwoAxisHelicoid.IntrinsicSurfaceMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Manifold Metric MeasureTheory
open scoped Topology ContDiff Manifold ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

set_option backward.isDefEq.respectTransparency false in
/-- A uniform first derivative bound between two smooth Riemannian
surfaces yields the same Lipschitz bound in their intrinsic metrics,
also for incomplete open submanifolds. -/
theorem intrinsic_map_lipschitz_of_differential
    {M N:Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [IsManifold 𝓘(ℝ,ℂ) ∞ N] [T2Space M] [T2Space N]
    [PreconnectedSpace M] [PreconnectedSpace N]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (h:SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    (F:M→N) (smF:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 F) (C:ℝ≥0)
    (bound:∀ p v,Real.sqrt (h.inner (F p) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F p v))
      ≤ C*Real.sqrt (g.inner p v v)) :
    letI:=intrinsicSurfaceMetric g
    letI:=intrinsicSurfaceMetric h
    LipschitzWith C F := by
  let _:=intrinsicSurfaceMetric g
  let _:=intrinsicSurfaceMetric h
  let _:RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):M→Type _) :=⟨g.toRiemannianMetric⟩
  let _:RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):N→Type _) :=⟨h.toRiemannianMetric⟩
  apply LipschitzWith.of_dist_le_mul
  intro p q
  apply le_of_forall_pos_le_add
  intro ε ep
  let δ:=ε/(C+1:ℝ)
  have dp:0<δ:=by dsimp [δ];positivity
  let R:ℝ≥0:=⟨dist p q+δ,by positivity⟩
  have close:Manifold.riemannianEDist 𝓘(ℝ,ℂ) p q < R:=by
    change edist p q<(R:ℝ≥0∞)
    rw [edist_dist,←ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_lt_ofReal_iff]
    · change dist p q<dist p q+δ;linarith
    · change 0<dist p q+δ;positivity
  obtain ⟨γ,g0,g1,sm,short,_,_⟩:=Manifold.exists_lt_locally_constant_of_riemannianEDist_lt close (zero_lt_one:(0:ℝ)<1)
  have path:ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 (F ∘ γ) (Icc 0 1):=(smF.comp (by exact sm)).contMDiffOn
  have ds:riemannianEDistOf h (F p) (F q)≤riemannianCurveELength h (F ∘ γ) 0 1:=by
    rw [riemannianCurveELength_eq_pathELength]
    exact Manifold.riemannianEDist_le_pathELength path (congrArg F g0) (congrArg F g1) zero_le_one
  have dl:riemannianCurveELength h (F ∘ γ) 0 1≤(C:ℝ≥0∞)*riemannianCurveELength g γ 0 1:=by
    unfold riemannianCurveELength
    rw [←lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have chain:=mfderiv_comp t (smF (γ t) |>.mdifferentiableAt (by simp)) ((sm t).mdifferentiableAt (by simp))
    have atOne:=DFunLike.congr_fun chain (1:ℝ)
    have b:riemannianCurveSpeed h (F ∘ γ) t≤(C:ℝ)*riemannianCurveSpeed g γ t:=by
      unfold riemannianCurveSpeed
      erw [atOne]
      exact bound _ _
    exact (ENNReal.ofReal_le_ofReal b).trans_eq ((ENNReal.ofReal_mul C.2).trans (congrArg (fun x:ℝ≥0∞=>x*ENNReal.ofReal (riemannianCurveSpeed g γ t)) (show ENNReal.ofReal (C:ℝ)=(C:ℝ≥0∞) from ENNReal.ofReal_coe_nnreal)))
  have sh:riemannianCurveELength g γ 0 1≤R:=by rw [riemannianCurveELength_eq_pathELength];exact short.le
  have rr:edist (F p) (F q)≤((C*R:ℝ≥0):ℝ≥0∞):=(ds.trans (dl.trans (mul_le_mul_right sh (C:ℝ≥0∞)))).trans_eq (by simp)
  rw [edist_dist,←ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_le_ofReal_iff (by positivity)] at rr
  have inc:(C:ℝ)*δ≤ε:=by
    change (C:ℝ)*(ε/((C:ℝ)+1))≤ε
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0<(C:ℝ)+1)]
    nlinarith
  change dist (F p) (F q)≤(C:ℝ)*(dist p q+δ) at rr
  linarith only [rr,inc]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.intrinsic_map_lipschitz_of_differential
