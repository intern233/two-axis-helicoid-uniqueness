import TwoAxisHelicoid.PaperCompactBoundedPoleJetSpan
import TwoAxisHelicoid.PaperBiholomorphicSpinPullbackRegularity
import TwoAxisHelicoid.PlaneChartOrientationCocycle

/-! A native holomorphic cotangent section on the complement of a point has
compatible analytic coefficients in all maximal holomorphic charts. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Bundle Topology
open scoped Topology ContDiff Manifold
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Evaluate a cotangent vector on the image of the unit vector of the specified chart. -/
def nativePunctureFormCoefficient (η : ∀ y : Y, SurfaceCanonicalFiber y)
    (d : OpenPartialHomeomorph Y ℂ) (z : ℂ) : ℂ :=
  η (d.symm z) (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ))

theorem nativePunctureFormCoefficient_analyticAt
    (η : ∀ y : Y, SurfaceCanonicalFiber y) (e : OpenPartialHomeomorph Y ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (z : ℂ) (hz : z ∈ e.target)
    (hη : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun y => (⟨y,η y⟩ : SurfaceCotangentTotal (Y:=Y))) (e.symm z)) :
    AnalyticAt ℂ (nativePunctureFormCoefficient η e) z := by
  have inv := contMDiffAt_symm_of_mem_maximalAtlas he hz
  have unit : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun w : ℂ => (⟨w,(1:ℂ)⟩ : TangentBundle 𝓘(ℂ) ℂ)) z :=
    by
      apply (tangent_trivialization_unit_section_holomorphic (Y:=ℂ) z).congr_of_eventuallyEq
      filter_upwards [] with w
      rw [TangentBundle.symmL_model_space]
      rfl
  have tan := inv.contMDiffAt_tangentMap (X:= (⟨z,(1:ℂ)⟩ : TangentBundle 𝓘(ℂ) ℂ))
      (by simp : ω + 1 ≤ ω)
  have vec : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun w => (⟨e.symm w,mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm w (1:ℂ)⟩ : TangentBundle 𝓘(ℂ) Y)) z :=
    tan.comp z unit
  have cov := hη.comp z inv
  have value := ContMDiffAt.clm_bundle_apply (F₁:=ℂ) (F₂:=ℂ)
    (E₁:=TangentSpace (M:=Y) 𝓘(ℂ)) (E₂:=Bundle.Trivial Y ℂ) (b:=fun w=>e.symm w) cov vec
  have scalar := (Bundle.contMDiffAt_totalSpace.mp value).2
  change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (nativePunctureFormCoefficient η e) z at scalar
  exact scalar.contDiffAt.analyticAt

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem nativePunctureFormCoefficient_change
    (η : ∀ y : Y, SurfaceCanonicalFiber y) (e d : OpenPartialHomeomorph Y ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
    (z : ℂ) (hz : z ∈ (e.symm.trans d).source) :
    nativePunctureFormCoefficient η e z =
      nativePunctureFormCoefficient η d ((e.symm.trans d) z) * deriv (e.symm.trans d) z := by
  let t := e.symm.trans d
  have ana : AnalyticAt ℂ t z := (complexAtlas_realized_transition he hd hz).analyticAt
  have htd : t z ∈ d.target := d.map_source hz.2
  have same : d.symm ∘ t =ᶠ[𝓝 z] e.symm := by
    filter_upwards [t.open_source.mem_nhds hz] with w hw
    exact d.left_inv hw.2
  have chain := mfderiv_comp_apply z
    ((contMDiffAt_symm_of_mem_maximalAtlas hd htd).mdifferentiableAt (by simp))
    ana.differentiableAt.mdifferentiableAt (1 : ℂ)
  have congr := same.mfderiv_eq (I:=𝓘(ℂ)) (I':=𝓘(ℂ))
  have atz : d.symm (t z) = e.symm z := d.left_inv hz.2
  have v : mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm z (1:ℂ) =
      mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm (t z) (deriv t z) := by
    have val := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) congr
    rw [mfderiv_eq_fderiv] at chain
    change mfderiv 𝓘(ℂ) 𝓘(ℂ) (d.symm ∘ t) z (1:ℂ) =
      mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm (t z) (deriv t z) at chain
    exact val.symm.trans chain
  calc
    nativePunctureFormCoefficient η e z = η (e.symm z)
          (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm (t z) (deriv t z)) := congrArg _ v
    _ = η (d.symm (t z)) (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm (t z) (deriv t z)) := by rw [atz]
    _ = nativePunctureFormCoefficient η d (t z) * deriv t z := by
      unfold nativePunctureFormCoefficient
      have H (L : ℂ →L[ℂ] ℂ) (w : ℂ) : L w = w * L 1 := by simpa using L.map_smul w 1
      exact (H ((η (d.symm (t z))).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm (t z))) (deriv t z)).trans (mul_comm _ _)

/-- Holomorphicity of the native covector away from the point implies globality
of its germ, with all chart transformation laws derived internally. -/
theorem nativePunctureFormCoefficient_isGlobal [T2Space Y] [CompactSpace Y]
    (p : Y) (d : OpenPartialHomeomorph Y ℂ) (η : ∀ y : Y, SurfaceCanonicalFiber y)
    (hol : ∀ y, y ≠ p → ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun x => (⟨x,η x⟩ : SurfaceCotangentTotal (Y:=Y))) y) :
    IsGlobalPuncturedFormGerm p d (nativePunctureFormCoefficient η d) := by
  refine ⟨nativePunctureFormCoefficient η,?_,?_,Filter.EventuallyEq.rfl⟩
  · intro e he z hz away
    exact nativePunctureFormCoefficient_analyticAt η e he z hz (hol (e.symm z) away)
  · intro e he f hf z hz _away
    exact nativePunctureFormCoefficient_change η e f he hf z hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nativePunctureFormCoefficient_analyticAt
#print axioms TwoAxisHelicoid.Paper.nativePunctureFormCoefficient_change
#print axioms TwoAxisHelicoid.Paper.nativePunctureFormCoefficient_isGlobal
