import TwoAxisHelicoid.PaperRawSingularDiskGerm
import TwoAxisHelicoid.ImmersedMinimalParametrization

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology InnerProductSpace Metric Manifold
open scoped Topology ContDiff Manifold

/-- Any regular harmonic conformal parametrization into the physical
leaf on an open domain lifts smoothly to its intrinsic surface. -/
theorem BlowdownRegularAtlas.harmonic_disk_smooth_intrinsic_lift
    {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (xr:x∈L \ S) (Y:ℂ→Fin 3→ℝ) {U:Set ℂ} (ou:IsOpen U)
    (hy : ∀ z∈U,(∀ j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z))
    (into : ∀ z∈U,coordinateToEuclidean (Y z)∈A.leaf x) :
    letI := A.intrinsicLeafTopology xr
    letI := A.intrinsicLeafChartedSpace xr
    ∃ F:ℂ→IntrinsicBlowdownLeaf A x,∀ z∈U,
      ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z ∧ IntrinsicBlowdownLeaf.cartesian A (F z)=Y z := by
  classical
  let _ := A.intrinsicLeafTopology xr
  let _ := A.intrinsicLeafChartedSpace xr
  let F := fun z:ℂ => (if h:z∈U then ⟨coordinateToEuclidean (Y z),into z h⟩ else ⟨x,A.mem_leaf_self x⟩ : IntrinsicBlowdownLeaf A x)
  have pos (z) (hz:z∈U) : (F z).position=coordinateToEuclidean (Y z) := by simp [F,hz]
  refine ⟨F,?_⟩
  intro z hz
  let p := F z
  let P := A.patches p.position (A.leaf_subset_regular xr p.mem_leaf)
  obtain ⟨k,r,rp,_,ks,k0,_,model⟩ := A.intrinsicLeaf_chart_at xr p
  obtain ⟨d,dp,_,_,leaf⟩ := A.leaf_contains_patch_nbhd xr p.mem_leaf P
  have zero : (0:ℂ)∈ball 0 (1/4096:ℝ) := mem_ball_self (by norm_num)
  have yp : ∀ᶠ b in 𝓝 z,(∀ j,HarmonicAt (fun t=>Y t j) b) ∧ ConformalCoordinateDerivatives Y b := by
    filter_upwards [ou.mem_nhds hz] with b hb
    exact ⟨(hy b hb).1,(hy b hb).2.1⟩
  have Yleaf : ∀ᶠ b in 𝓝 z,b≠z → coordinateToEuclidean (Y b)∈A.leaf x := by
    filter_upwards [ou.mem_nhds hz] with b hb
    exact fun _=>into b hb
  have Pp : ∀ᶠ b in 𝓝 (0:ℂ),(∀ j,HarmonicAt (fun t=>P.position t j) b) ∧ ConformalCoordinateDerivatives P.position b := by
    filter_upwards [isOpen_ball.mem_nhds zero] with b hb
    exact ⟨fun j=>(P.harmonic b hb).comp_CLM (ContinuousLinearMap.proj j),P.conformal b hb⟩
  have Pleaf : ∀ᶠ b in 𝓝 (0:ℂ), b≠0 → coordinateToEuclidean (P.position b)∈A.leaf x := by
    filter_upwards [ball_mem_nhds (0:ℂ) dp] with b hb
    exact fun _=>(leaf b hb).1
  obtain ⟨_,lift,_⟩ := raw_punctured_harmonic_minimal_disks_have_unique_germ finer A regular xr xr Y P.position
    (pos z hz).symm P.center yp Pp (hy z hz).2.2 (P.regular 0 zero) Yleaf Pleaf
  have cf : ContinuousAt F z := by
    apply continuousAt_def.mpr
    intro V hv
    have nV : k.symm ⁻¹' V ∈ 𝓝 (0:ℂ) := k0 ▸ (k.tendsto_symm ks).eventually hv
    filter_upwards [ou.mem_nhds hz,lift _ (inter_mem (ball_mem_nhds (0:ℂ) rp) nV)] with w hw hin
    obtain ⟨b,⟨hb,bV⟩,eq⟩ := hin
    have equal : k.symm b = F w := IntrinsicBlowdownLeaf.ext ((model b hb).trans
      ((congrArg coordinateToEuclidean eq).trans (pos w hw).symm))
    change F w ∈ V
    rw [←equal]
    exact bV
  have germ : IntrinsicBlowdownLeaf.cartesian A ∘ F =ᶠ[𝓝 z] Y := by
    filter_upwards [ou.mem_nhds hz] with w hw
    exact congrArg WithLp.ofLp (pos w hw)
  refine ⟨?_,germ.self_of_nhds⟩
  apply contMDiffAt_iff_target.mpr
  refine ⟨cf,?_⟩
  let e := chartAt ℂ p
  have an : AnalyticAt ℝ Y z := analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt ((hy z hz).1 j)
  have smooth := continuous_surface_parameter_chart_smooth
    (A.intrinsicLeaf_chart_geometry xr e (chart_mem_atlas ℂ p)).1 (mem_chart_source ℂ p) cf
    (an.contDiffAt.congr_of_eventuallyEq germ)
  exact smooth.contMDiffAt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.harmonic_disk_smooth_intrinsic_lift
