import TwoAxisHelicoid.C1RegularValuePersistence
import TwoAxisHelicoid.C1DifferenceLimits
import TwoAxisHelicoid.EmbeddedParameterNoTransverseCrossing
import TwoAxisHelicoid.FirstContactTangentPlanes

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Module Function
open scoped Topology ContDiff

/-- Actual C1 limits of two patches in the same embedded surfaces cannot
meet transversely. The approximating patches may overlap: at a common
point their tangent maps factor through the same original surface chart.
Thus no artificial disjoint-sheet assumption is needed. -/
theorem embedded_c1_limits_same_tangent_plane
    {ι M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {l : Filter ι} [l.NeBot] (Y : ι → M → Fin 3 → ℝ)
    (embedded : ∀ i,IsEmbedding (Y i))
    (regular : ∀ i q,RegularImmersionChart (Y i) (chartAt ℂ q))
    (φ ψ : ι → ℂ → M) {f g : ℂ → Fin 3 → ℝ}
    {U V : Set ℂ} (openU : IsOpen U) (openV : IsOpen V)
    (sf : ∀ z∈U,ContDiffAt ℝ 1 f z) (sg : ∀ z∈V,ContDiffAt ℝ 1 g z)
    (df : ∀ i z,z∈U → DifferentiableAt ℝ (Y i∘φ i) z)
    (dg : ∀ i z,z∈V → DifferentiableAt ℝ (Y i∘ψ i) z)
    (cf : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (Y i∘φ i)) (fderiv ℝ f) l U)
    (cg : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (Y i∘ψ i)) (fderiv ℝ g) l V)
    {z w : ℂ} (zU : z∈U) (wV : w∈V)
    (vf : Tendsto (fun i => Y i (φ i z)) l (𝓝 (f z)))
    (vg : Tendsto (fun i => Y i (ψ i w)) l (𝓝 (g w)))
    (equal : f z=g w)
    (injf : Injective (fderiv ℝ f z)) (injg : Injective (fderiv ℝ g w)) :
    (fderiv ℝ f z).range=(fderiv ℝ g w).range := by
  let F := fun x:ℂ × ℂ => f x.1-g x.2
  let G := fun i (x:ℂ × ℂ) => Y i (φ i x.1)-Y i (ψ i x.2)
  have dF (x:ℂ × ℂ) (hx:x∈U×ˢV) :
      HasFDerivAt F ((fderiv ℝ f x.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)-
        (fderiv ℝ g x.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) x :=
    (((sf _ hx.1).differentiableAt one_ne_zero).hasFDerivAt.comp x
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).sub
      (((sg _ hx.2).differentiableAt one_ne_zero).hasFDerivAt.comp x
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt)
  have dG (i:ι) (x:ℂ × ℂ) (hx:x∈U×ˢV) :
      HasFDerivAt (G i) ((fderiv ℝ (Y i∘φ i) x.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)-
        (fderiv ℝ (Y i∘ψ i) x.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) x :=
    ((df i _ hx.1).hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).sub
      ((dg i _ hx.2).hasFDerivAt.comp x (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt)
  by_contra different
  have onto : Surjective (fderiv ℝ F (z,w)) := by
    rw [(dF (z,w) ⟨zU,wV⟩).fderiv]
    intro y
    obtain ⟨u,v,h⟩ := difference_surjective_of_distinct_tangent_planes _ _ injf injg
      (by norm_num) different y
    exact ⟨(u,v),h⟩
  have smooth : ContDiffAt ℝ 1 F (z,w) :=
    ((sf z zU).comp (z,w) contDiffAt_fst).sub ((sg w wV).comp (z,w) contDiffAt_snd)
  have derivative := locally_uniform_derivative_difference
    (fun q hq => (sf q hq).differentiableAt one_ne_zero)
    (fun q hq => (sg q hq).differentiableAt one_ne_zero) df dg cf cg
  have pers := c1_regular_value_persists (openU.prod openV) ⟨zU,wV⟩
    ((openU.prod openV).mem_nhds ⟨zU,wV⟩) smooth onto
    (Eventually.of_forall fun i x hx => (dG i x hx).differentiableAt) (vf.sub vg) derivative
  obtain ⟨i,⟨a,b⟩,⟨aU,bV⟩,hit,onto'⟩ := pers.exists
  have fzero : F (z,w)=0 := sub_eq_zero.mpr equal
  have actual : Y i (φ i a)=Y i (ψ i b) := sub_eq_zero.mp (hit.trans fzero)
  have no := embedded_parameter_difference_not_surjective (embedded i) (regular i)
    (df i a aU).hasFDerivAt (dg i b bV).hasFDerivAt actual
  rw [(dG i (a,b) ⟨aU,bV⟩).fderiv] at onto'
  exact no onto'

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.embedded_c1_limits_same_tangent_plane
