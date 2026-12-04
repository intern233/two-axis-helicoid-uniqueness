import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Separation.Hausdorff

namespace TwoAxisHelicoid.Paper
open Filter Set Topology Function
open scoped Topology

/-- A spatially continuous map into an injectively immersed sigma-compact
space is intrinsically continuous on a dense open subset of any Baire
parameter domain. No ambient embedding or properness is required. -/
theorem intrinsic_lift_continuous_on_dense_open
    {X M Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [TopologicalSpace M] [SigmaCompactSpace M] [TopologicalSpace Y] [T2Space Y]
    {j : M → Y} (cj : Continuous j) (ij : Injective j)
    (f : X → M) (cf : Continuous (j ∘ f)) :
    ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, ContinuousAt f x := by
  let K := compactCovering M
  let F := fun n : ℕ => (j ∘ f) ⁻¹' (j '' K n)
  have compact (n) : IsCompact (K n) := isCompact_compactCovering M n
  have closed (n) : IsClosed (F n) := ((compact n).image cj).isClosed.preimage cf
  have cover : ⋃ n, F n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_mem_compactCovering (f x)
    exact mem_iUnion.mpr ⟨n,f x,hn,rfl⟩
  refine ⟨⋃ n, interior (F n), isOpen_iUnion (fun _ => isOpen_interior),
    dense_iUnion_interior_of_closed closed cover,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  have nearK : ∀ᶠ y in 𝓝 x, f y ∈ K n := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hn] with y hy
    obtain ⟨p,hp,e⟩ := hy
    exact ij e ▸ hp
  apply continuousAt_def.mpr
  intro W hw
  obtain ⟨V,vw,ov,xv⟩ := mem_nhds_iff.mp hw
  apply Filter.mem_of_superset _ (Set.preimage_mono vw)
  have closedBad := (((compact n).inter_right ov.isClosed_compl).image cj).isClosed
  have avoid : j (f x) ∉ j '' (K n ∩ Vᶜ) := by
    rintro ⟨p,⟨_,hp⟩,eq⟩
    exact hp ((ij eq).symm ▸ xv)
  have near := cf.continuousAt.preimage_mem_nhds (closedBad.isOpen_compl.mem_nhds avoid)
  filter_upwards [nearK,near] with y hy h
  by_contra outside
  exact h ⟨f y,⟨hy,outside⟩,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.intrinsic_lift_continuous_on_dense_open
