import TwoAxisHelicoid.EmbeddedC1LimitTangentPlanes
import TwoAxisHelicoid.MinimalTangencyContactRigidity

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Module Function InnerProductSpace
open scoped Topology ContDiff

/-- Two regular minimal C1 limit patches of the same actual embedded
surfaces either have disjoint images or agree as genuine open surface
patches at each intersection. This is compatibility of the limiting
leaves, obtained without assuming a lamination or sheet separation. -/
theorem embedded_minimal_c1_limits_compatible
    {ι M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {l : Filter ι} [l.NeBot] (Y : ι → M → Fin 3 → ℝ)
    (embedded : ∀ i,IsEmbedding (Y i))
    (regular : ∀ i q,RegularImmersionChart (Y i) (chartAt ℂ q))
    (φ ψ : ι → ℂ → M) {f g : ℂ → Fin 3 → ℝ}
    {U V : Set ℂ} (openU : IsOpen U) (openV : IsOpen V)
    (sf : AnalyticOnNhd ℝ f U) (sg : AnalyticOnNhd ℝ g V)
    (hf : HarmonicOnNhd f U) (hg : HarmonicOnNhd g V)
    (conf : ∀ z∈U,ConformalCoordinateDerivatives f z)
    (cong : ∀ z∈V,ConformalCoordinateDerivatives g z)
    (injf : ∀ z∈U,Injective (fderiv ℝ f z)) (injg : ∀ z∈V,Injective (fderiv ℝ g z))
    (df : ∀ i z,z∈U → DifferentiableAt ℝ (Y i∘φ i) z)
    (dg : ∀ i z,z∈V → DifferentiableAt ℝ (Y i∘ψ i) z)
    (cf : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (Y i∘φ i)) (fderiv ℝ f) l U)
    (cg : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (Y i∘ψ i)) (fderiv ℝ g) l V)
    (vf : TendstoLocallyUniformlyOn (fun i => Y i∘φ i) f l U)
    (vg : TendstoLocallyUniformlyOn (fun i => Y i∘ψ i) g l V)
    {z w : ℂ} (zU : z∈U) (wV : w∈V) (equal : f z=g w)
    {U₀ V₀ : Set ℂ} (nearU : U₀∈𝓝 z) (nearV : V₀∈𝓝 w) :
    ∃ P Q : Set ℂ,IsOpen P ∧ IsOpen Q ∧ z∈P ∧ w∈Q ∧ P⊆U₀ ∧ Q⊆V₀ ∧
      InjOn f P ∧ InjOn g Q ∧ f '' P=g '' Q := by
  have tangents (a b:ℂ) (aU:a∈U) (bV:b∈V) (meet:f a=g b) :
      (fderiv ℝ f a).range=(fderiv ℝ g b).range :=
    embedded_c1_limits_same_tangent_plane Y embedded regular φ ψ openU openV
      (fun a ha => (sf a ha).contDiffAt) (fun b hb => (sg b hb).contDiffAt) df dg cf cg
      aU bV (vf.tendsto_at aU) (vg.tendsto_at bV) meet (injf a aU) (injg b bV)
  have same := tangents z w zU wV equal
  have localf : ∀ᶠ a in 𝓝 z,(∀ j,HarmonicAt (fun x => f x j) a) ∧ ConformalCoordinateDerivatives f a := by
    filter_upwards [openU.mem_nhds zU] with a ha
    exact ⟨fun j => (hf a ha).comp_CLM (ContinuousLinearMap.proj j),conf a ha⟩
  have localg : ∀ᶠ b in 𝓝 w,(∀ j,HarmonicAt (fun x => g x j) b) ∧ ConformalCoordinateDerivatives g b := by
    filter_upwards [openV.mem_nhds wV] with b hb
    exact ⟨fun j => (hg b hb).comp_CLM (ContinuousLinearMap.proj j),cong b hb⟩
  have contacts : ∀ᶠ a in 𝓝 z,∀ b∈V,f a=g b →
      (fderiv ℝ f a).range=(fderiv ℝ g b).range := by
    filter_upwards [openU.mem_nhds zU] with a ha
    exact fun b hb meet => tangents a b ha hb meet
  obtain ⟨L,e,d,ea,db,ex,dy⟩ := tangent_sheet_projection_charts
    (sf z zU).contDiffAt (sg w wV).contDiffAt (injf z zU) (injg w wV) same
  have inclusion := minimal_all_contacts_tangent_germs_coincide localf localg
    (injf z zU) (injg w wV) equal same
    (inter_mem nearV (d.open_source.mem_nhds db)) (openV.mem_nhds wV) contacts
  obtain ⟨P,Q,po,qo,zp,wq,pu,qv,fi,gi,eq⟩ :=
    equal_open_sheet_patches ea db ex dy equal nearU inter_subset_right inclusion
  exact ⟨P,Q,po,qo,zp,wq,pu,qv.trans inter_subset_left,fi,gi,eq⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.embedded_minimal_c1_limits_compatible
