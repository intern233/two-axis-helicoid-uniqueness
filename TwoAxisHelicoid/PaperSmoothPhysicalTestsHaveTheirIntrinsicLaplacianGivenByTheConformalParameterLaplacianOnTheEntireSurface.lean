import TwoAxisHelicoid.PaperIntrinsicLogRadiusInChart
import TwoAxisHelicoid.PaperSmoothSpatialTestLaplacian

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory Manifold Complex Function Topology Matrix Laplacian InnerProductSpace
open scoped Manifold Topology ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

private theorem smooth_test_local_weak_equation {V φ:ℂ→ℝ} (sf:ContDiff ℝ ∞ φ)
    (cf:HasCompactSupport φ) (reg:∀z∈tsupport φ,ContDiffAt ℝ ∞ V z):
    (∫ z,φ z*(Δ V) z+(planePartial 1 φ z*planePartial 1 V z+planePartial I φ z*planePartial I V z))=0:=by
  let Q:=fun v z:ℂ=>φ z*planePartial v V z
  have off(v z:ℂ)(o:z∉tsupport φ):Q v z=0:=by simp [Q,image_eq_zero_of_notMem_tsupport o]
  have supp(v:ℂ):tsupport (Q v)⊆tsupport φ:=by
    apply closure_minimal _ (isClosed_tsupport _)
    exact fun z hz=>by by_contra out;exact hz (off v z out)
  have dv{z:ℂ}(h:ContDiffAt ℝ ∞ V z)(v:ℂ):ContDiffAt ℝ ∞ (planePartial v V) z:=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z (h.fderiv_right (m:=∞) (by simp))
  have sm(v:ℂ):ContDiff ℝ ∞ (Q v):=by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz:z∈tsupport φ
    · exact sf.contDiffAt.mul (dv (reg z hz) v)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (fun h=>hz (supp v h)))
  have cp(v:ℂ):HasCompactSupport (Q v):=HasCompactSupport.intro cf (off v)
  have di(v:ℂ):Integrable (planePartial v (Q v)):=
    (((sm v).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport ((cp v).fderiv_apply ℝ v)
  calc
    _=∫z,planePartial 1 (Q 1) z+planePartial I (Q I) z:=by
      apply integral_congr_ae (Eventually.of_forall fun z=>?_)
      by_cases hz:z∈tsupport φ
      · rw [smooth_plane_laplacian_in_two_directions (reg z hz)]
        simp only [Q,planePartial_mul (sf.differentiable (by simp) z) ((dv (reg z hz) _).differentiableAt (by simp))]
        ring
      · simp only [planePartial,image_eq_zero_of_notMem_tsupport hz,fderiv_of_notMem_tsupport ℝ hz,
          fderiv_of_notMem_tsupport ℝ (fun h=>hz (supp 1 h)),fderiv_of_notMem_tsupport ℝ (fun h=>hz (supp I h)),
          _root_.zero_apply,zero_mul,add_zero]
    _=0:=by
      rw [integral_add (di 1) (di I)]
      change (∫z,fderiv ℝ (Q 1) z 1)+(∫z,fderiv ℝ (Q I) z I)=0
      rw [plane_compact_derivative_integral_zero (sm 1) (cp 1) 1,plane_compact_derivative_integral_zero (sm I) (cp I) I,zero_add]

/-- The intrinsic Laplacian of any smooth function on the actual surface,
in a genuine conformal disk, agrees with the parameter Laplacian divided
by the physical area density. This also applies across the compact core. -/
theorem PaperSurface.physical_laplacian_in_any_genuine_conformal_disk (s:PaperSurface)
    (q:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞)
    (geom:∀z∈q.source,(∀k,HarmonicAt (fun w=>s.position (q w) k) z) ∧
      ConformalCoordinateDerivatives (s.position ∘ q) z ∧ Injective (fderiv ℝ (s.position ∘ q) z))
    {h:s.carrier→ℝ}(sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ h) {z:ℂ}(src:z∈q.source):
    let Y:=s.position ∘ q
    (planePartial 1 Y z ⬝ᵥ planePartial 1 Y z)*ΔG (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric ⟨h,sm⟩ (q z)=(Δ (h ∘ q)) z:=by
  intro Y
  let _:=ChartedSpace.locallyCompactSpace ℂ s.carrier
  let _:=s.closedEmbedding.isEmbedding.secondCountableTopology
  let g:=s.physicalInducedMetric
  let D:=ΔG (I:=𝓘(ℝ,ℂ)) g ⟨h,sm⟩
  let l:=fun w=>planePartial 1 Y w ⬝ᵥ planePartial 1 Y w
  have an(w:ℂ)(i:w∈q.source):AnalyticAt ℝ Y w:=analyticAt_pi_iff.mpr fun k=>_root_.HarmonicAt.analyticAt ((geom w i).1 k)
  have la(w:ℂ)(i:w∈q.source):AnalyticAt ℝ l w:=
    (spatialDotBilinear.analyticAt_bilinear (_, _)).comp₂ (planePartial_analyticAt (an w i) 1) (planePartial_analyticAt (an w i) 1)
  have dc:Continuous D:=(divergence_g_contMDiff g (gradG (I:=𝓘(ℝ,ℂ)) g ⟨h,sm⟩)).continuous
  have reg(w:ℂ)(i:w∈q.source):ContDiffAt ℝ ∞ (h ∘ q) w:=
    (sm.contMDiffAt.comp w (q.contMDiffOn_toFun.contMDiffAt (q.open_source.mem_nhds i))).contDiffAt
  have vreg(w:ℂ)(i:w∈q.source)(v:ℂ):ContDiffAt ℝ ∞ (planePartial v (planePartial v (h ∘ q))) w:=by
    have aux{f:ℂ→ℝ}(hf:ContDiffAt ℝ ∞ f w):ContDiffAt ℝ ∞ (planePartial v f) w:=
      (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp w (hf.fderiv_right (m:=∞) (by simp))
    exact aux (aux (reg w i))
  have lc:ContinuousOn l q.source:=fun w i=>(la w i).continuousAt.continuousWithinAt
  have qc(v:ℂ):ContinuousOn (planePartial v (planePartial v (h ∘ q))) q.source:=
    fun w i=>(vreg w i v).continuousAt.continuousWithinAt
  have gc:ContinuousOn (Δ (h ∘ q)) q.source:=
    (qc 1 |>.add (qc I)).congr (fun w i=>smooth_plane_laplacian_in_two_directions (reg w i))
  have m(w:ℂ)(i:w∈q.source):=s.harmonic_parameter_bilinear_metric q i (geom w i).1 (geom w i).2.1 (geom w i).2.2
  apply continuous_plane_sources_eq_of_weak_tests q.open_source (lc.mul (dc.comp_continuousOn q.contMDiffOn_toFun.continuousOn)) gc _ src
  intro φ sf cf sub
  refine ⟨_,compact_test_dirichlet_flux_integrable sf cf (fun w i=>(reg w (sub i)).of_le (by simp)),?_,smooth_test_local_weak_equation sf cf (fun w i=>reg w (sub i))⟩
  exact intrinsic_parameter_weak_laplacian g q l (fun w i=>(m w i).1.le)
    (fun w i=>((PartialDiffeomorph.isLocalDiffeomorphAt (I:=𝓘(ℝ,ℂ)) (J:=𝓘(ℝ,ℂ)) (n:=∞) q i).mfderivToContinuousLinearEquiv (by simp)).surjective)
    (fun w i=>(m w i).2) sm sf cf sub
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.physical_laplacian_in_any_genuine_conformal_disk
