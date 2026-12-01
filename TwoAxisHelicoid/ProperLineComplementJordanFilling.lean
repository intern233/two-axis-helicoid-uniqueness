import TwoAxisHelicoid.ProperPlaneLineJordanAvoidance

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Metric

/-- Every genuine Jordan curve in a component of the complement of
any family of proper plane lines bounds its genuine closed Jordan disk
inside that same component. The proof does not replace the full
simple-connectivity statement by this Jordan-curve criterion. -/
theorem proper_line_complement_component_jordan_filling
    {ι : Type*} (ξ : ι → ℝ → ℂ) (closed : ∀ i, IsClosedEmbedding (ξ i))
    (p : ℂ) (γ : sphere (0 : ℂ) 1 → ℂ) (embedded : IsEmbedding γ)
    (inside : range γ⊆connectedComponentIn (⋃ i, range (ξ i))ᶜ p) :
    ∃ H : ℂ ≃ₜ ℂ, H '' range γ=sphere (0 : ℂ) 1 ∧
      H.symm '' closedBall (0 : ℂ) 1⊆connectedComponentIn (⋃ i, range (ξ i))ᶜ p := by
  obtain ⟨H,round⟩ := proved_planar_schoenflies γ embedded
  have noLine (i : ι) (t : ℝ) : H (ξ i t)∉sphere (0 : ℂ) 1 := by
    intro onCircle
    obtain ⟨z,hz,equal⟩ := round.symm ▸ onCircle
    have zin : z=ξ i t := H.injective equal
    have omitted := connectedComponentIn_subset _ _ (inside hz)
    apply omitted
    rw [zin]
    exact mem_iUnion.mpr ⟨i,mem_range_self t⟩
  have filledOutside : H.symm '' closedBall (0 : ℂ) 1⊆(⋃ i, range (ξ i))ᶜ := by
    intro z hz onLine
    obtain ⟨i,t,eq⟩ := mem_iUnion.mp onLine
    rw [← eq] at hz
    exact proper_plane_line_avoiding_jordan_boundary_misses_filling (ξ i) (closed i) H (noLine i) t hz
  let c : sphere (0 : ℂ) 1 := ⟨1,by norm_num [mem_sphere,dist_zero_right]⟩
  have onCircle : H (γ c)∈sphere (0 : ℂ) 1 := round ▸ mem_image_of_mem H (mem_range_self c)
  have inDisk : γ c∈H.symm '' closedBall (0 : ℂ) 1 :=
    ⟨H (γ c),sphere_subset_closedBall onCircle,H.symm_apply_apply _⟩
  have connected : IsPreconnected (H.symm '' closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).isPreconnected.image H.symm H.symm.continuous.continuousOn
  have same := connectedComponentIn_eq (inside (mem_range_self c))
  refine ⟨H,round,?_⟩
  rw [same]
  exact connected.subset_connectedComponentIn inDisk filledOutside

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.proper_line_complement_component_jordan_filling
