import TwoAxisHelicoid.PaperRawOriginalIntrinsicCurvatureControlTrapsEverySmallConnectedComponent
import TwoAxisHelicoid.SurfacePositiveDilation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold

/-- The same trapping constant applies uniformly to every raw dilation
of a genuine original surface, in physical length and curvature units. -/
theorem scaled_original_intrinsic_curvature_control_traps_a_uniform_small_component :
    ∃δ:ℝ,0<δ ∧ δ<1/4096 ∧ ∀(s:PaperSurface)(p:s.carrier)(b K R:ℝ),0<b → 0<K → 0<R → 1≤K*R →
    let X:=fun q=>b • coordinateToEuclidean (s.position q)
    let Y:=fun q=>b • s.position q
    (∀q:s.carrier,HasShortPhysicalPath X p q (2*R)→surfaceCurvatureScale Y q≤2*K) →
    ∀q∈connectedComponentIn (X ⁻¹' ball (X p) (K⁻¹/4*δ)) p,
      HasShortPhysicalPath X p q (80*dist (X q) (X p)) ∧ surfaceCurvatureScale Y q≤2*K:=by
  obtain ⟨δ,dp,ds,trap⟩:=original_intrinsic_curvature_control_traps_a_uniform_small_physical_component
  refine ⟨δ,dp,ds,?_⟩
  intro s p b K R bp kp rp large X Y bounded
  let X₀:=coordinateToEuclidean ∘ s.position
  have scale(u v:s.carrier):dist (X u) (X v)=b*dist (X₀ u) (X₀ v):=by
    change dist (b • X₀ u) (b • X₀ v)=_;rw [dist_smul₀,Real.norm_of_nonneg bp.le]
  have cur(q:s.carrier):surfaceCurvatureScale Y q=surfaceCurvatureScale s.position q/b:=by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal bp 0 q
  have bK:0<b*K:=mul_pos bp kp
  have old(q:s.carrier)(path:HasShortPhysicalPath X₀ p q (2*(R/b))):surfaceCurvatureScale s.position q≤2*(b*K):=by
    have next:=path.of_dist_scale bp scale
    rw [show b*(2*(R/b))=2*R by field_simp] at next
    have bd:=bounded q next
    rw [cur,div_le_iff₀ bp] at bd
    linarith only [bd,mul_comm b K,mul_assoc (2:ℝ) K b]
  have room:1≤b*K*(R/b):=by rwa [show b*K*(R/b)=K*R by field_simp]
  have prior:=trap s p (b*K) (R/b) bK (div_pos rp bp) room old
  have seteq:X ⁻¹' ball (X p) (K⁻¹/4*δ)=X₀ ⁻¹' ball (X₀ p) ((b*K)⁻¹/4*δ):=by
    ext q
    simp only [mem_preimage,mem_ball,scale]
    have n: b*((b*K)⁻¹/4*δ)=K⁻¹/4*δ:=by field_simp
    rw [←n,mul_lt_mul_iff_right₀ bp]
  intro q qmem
  rw [seteq] at qmem
  obtain ⟨path,cbound⟩:=prior q qmem
  refine ⟨?_,?_⟩
  · have out:=path.of_dist_scale bp scale
    rwa [scale,show 80*(b*dist (X₀ q) (X₀ p))=b*(80*dist (X₀ q) (X₀ p)) by ring]
  · rw [cur,div_le_iff₀ bp]
    linarith only [cbound,mul_comm b K,mul_assoc (2:ℝ) K b]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.scaled_original_intrinsic_curvature_control_traps_a_uniform_small_component
