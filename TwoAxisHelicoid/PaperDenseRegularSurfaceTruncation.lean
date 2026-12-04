import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TwoAxisHelicoid.PaperDifferentiableCriticalTilt
import TwoAxisHelicoid.PaperTiltedLevelChartDerivative

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Function Set Matrix Topology Metric Filter Manifold
open scoped Topology ContDiff Manifold

/-- Compactly supported cutoffs and the potentially nonproper physical
immersion are sufficient to choose a globally regular defining function.
A finite subcover of the cutoff support supplies all exceptional parameters. -/
theorem regular_compact_core_of_conformal_immersed_atlas {M:Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (Y:M→Fin 3→ℝ) (sy:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y)
    (e:M→OpenPartialHomeomorph M ℂ) (cover:∀ p,p∈(e p).source)
    (param:∀ p z,z∈(e p).target →
      ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (e p).symm z ∧
      AnalyticAt ℝ (Y ∘ (e p).symm) z ∧ ConformalCoordinateDerivatives (Y ∘ (e p).symm) z ∧
      Injective (fderiv ℝ (Y ∘ (e p).symm) z))
    {K:Set M} (ck:IsCompact K) :
    ∃ ρ:M→ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ ρ ∧ K⊆{q|0<ρ q} ∧
      IsCompact (closure {q|0<ρ q}) ∧ ∀ q,ρ q=0→mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ) ρ q≠0 := by
  classical
  obtain ⟨χ,sc,compact,_,one⟩:=smooth_compact_cutoff_on_surface_core ck
  apply regular_tilt_domain_contains_compact_core sy ck sc compact one
  obtain ⟨I,sub⟩:=compact.isCompact.elim_finite_subcover (fun p=>(e p).source) (fun p=>(e p).open_source)
    (fun p _=>mem_iUnion.mpr ⟨p,cover p⟩)
  let chart: I→OpenPartialHomeomorph M ℂ:=fun i=>e i
  let y:=fun i:I=>Y ∘ (chart i).symm
  let c:=fun i:I=>χ ∘ (chart i).symm
  let f:=fun i:I=>fun z=>Real.log (c i z)
  let D:=fun i:I=>{z|z∈(chart i).target ∧ 0<c i z}
  have den:=dense_slopes_and_levels_regular_in_physical_charts y f D (fun i z hz=>by
    obtain ⟨sm,ay,con,im⟩:=param i z hz.1
    have zz:ContDiffAt ℝ ∞ (c i) z:=((sc ((chart i).symm z)).comp z sm).contDiffAt
    exact ⟨ay,con,im,((zz.log hz.2.ne').of_le (by simp))⟩)
  refine den.mono ?_
  intro v hv q zero van
  obtain ⟨cp,level⟩:=physical_tilt_zero_log_level zero
  obtain ⟨j,mem⟩:=mem_iUnion.mp (sub (subset_tsupport χ (show q∈support χ from cp.ne')))
  obtain ⟨ji,hq⟩:=mem_iUnion.mp mem
  let i:I:=⟨j,ji⟩
  let φ:ℂ→M:=(e j).symm
  let z:ℂ:=e j q
  have zt:z∈(e j).target:=(e j).map_source hq
  have eq:φ z=q:=(e j).left_inv hq
  obtain ⟨sm,ay,_,_⟩:=param j z zt
  have cv:c i z=χ q:=congrArg χ eq
  have yv:y i z=Y q:=congrArg Y eq
  have nz:=hv i z ⟨zt,cv ▸ cp⟩ (by simpa only [f,cv,yv] using level)
  have sz:ContDiffAt ℝ ∞ (c i) z:=((sc (φ z)).comp z sm).contDiffAt
  have dn:=physical_tilt_nondegenerate_in_chart (Y:=y i) (χ:=c i) v ay.differentiableAt
    (sz.differentiableAt (by simp)) (cv ▸ cp) nz
  apply dn
  have sr:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ (physicalTiltDefining Y χ v):=
    (sc.mul (Real.contDiff_exp.contMDiff.comp ((spatialDotBilinear v.1).contDiff.contMDiff.comp sy))).sub contMDiff_const
  have comp:=mfderiv_comp z ((sr (φ z)).mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp))
  have atφ:mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ) (physicalTiltDefining Y χ v) (φ z)=0:=by rw [eq];exact van
  rw [mfderiv_eq_fderiv,atφ] at comp
  ext w
  exact congrArg (fun T:ℂ→L[ℝ]ℝ=>T w) comp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_compact_core_of_conformal_immersed_atlas
