import TwoAxisHelicoid.PaperHalfspaceGlobalParameter
import TwoAxisHelicoid.PaperStatements
import TwoAxisHelicoid.PaperGeometricNormalCross
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.ContMDiff.OpenSubtype

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Matrix InnerProductSpace Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace

/-- Package the globally defined inverse of a full real parameter chart
as a genuine smooth diffeomorphism from its target open domain. -/
def fullParameterDiffeomorph {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] (c:OpenPartialHomeomorph M ℂ) (src:c.source=univ)
    (U:TopologicalSpace.Opens ℂ) (tar:c.target=(U:Set ℂ)) (cm:c∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ M) :
    Diffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) U M ∞ where
  toFun z:=c.symm z
  invFun x:=⟨c x,by change c x∈(U:Set ℂ); rw [←tar];exact c.map_source (src ▸ mem_univ x)⟩
  left_inv z:=Subtype.ext (c.right_inv (tar ▸ z.property))
  right_inv x:=c.left_inv (src ▸ mem_univ x)
  contMDiff_toFun:=fun z=> (contMDiffAt_symm_of_mem_maximalAtlas cm (tar ▸ z.property)).comp z
    (contMDiff_subtype_val (I:=𝓘(ℝ,ℂ)) (n:=∞) z)
  contMDiff_invFun:=by
    apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff (I:=𝓘(ℝ,ℂ)) (J:=𝓘(ℝ,ℂ)) U _).mp
    intro x
    exact contMDiffAt_of_mem_maximalAtlas cm (src ▸ mem_univ x)

/-- Coordinate harmonicity of a space-valued function is its actual
vector harmonicity, and the Cartesian chart's two real columns give
the Euclidean orthogonality and equal length of the physical immersion. -/
theorem physical_geometry_of_harmonic_immersion_chart {M:Type*} [TopologicalSpace M]
    {X:M→Fin 3→ℝ} (c:OpenPartialHomeomorph M ℂ) (data:HarmonicImmersionChart X c)
    {z:ℂ} (hz:z∈c.target) :
    let Y:=coordinateToEuclidean ∘ (X ∘ c.symm)
    HarmonicAt Y z ∧ (⟪fderiv ℝ Y z 1,fderiv ℝ Y z I⟫=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖) ∧
      Function.Injective (fderiv ℝ Y z) := by
  let F:=X ∘ c.symm
  obtain ⟨hh,iso,reg⟩:=data z hz
  have sm : ContDiffAt ℝ 2 F z:=contDiffAt_pi.mpr (fun j=>(hh j).1)
  have zero (j:Fin 3):∀ᶠ w in 𝓝 z,(Δ F) w j=0 := by
    filter_upwards [sm.laplacian_CLM_comp_left_nhds (l:=ContinuousLinearMap.proj j), (hh j).2] with w comm vanish
    exact comm.symm.trans vanish
  have hv : HarmonicAt F z:=⟨sm,(eventually_all.mpr zero).mono (fun _ eq=>funext eq)⟩
  have hd:=(coordinateToEuclidean.hasFDerivAt.comp z (sm.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  let D:=coordinateToEuclidean.comp (fderiv ℝ F z)
  obtain ⟨eq,ortho⟩:=(conformalCoordinateDerivatives_iff_dot (sm.differentiableAt two_ne_zero)).mp iso
  have sq : ‖D 1‖^2=‖D I‖^2:=by
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,inner_eq_dot,inner_eq_dot]
    exact eq
  have os : ⟪D 1,D I⟫=0:=by rw [inner_eq_dot];exact ortho
  refine ⟨hv.comp_CLM coordinateToEuclidean,?_⟩
  change (⟪fderiv ℝ (coordinateToEuclidean ∘ F) z 1,fderiv ℝ (coordinateToEuclidean ∘ F) z I⟫=0 ∧ _) ∧ _
  rw [hd]
  exact ⟨⟨os,by nlinarith [norm_nonneg (D 1),norm_nonneg (D I)]⟩,surfaceCartesianEquiv.symm.injective.comp reg⟩

end TwoAxisHelicoid.Paper
