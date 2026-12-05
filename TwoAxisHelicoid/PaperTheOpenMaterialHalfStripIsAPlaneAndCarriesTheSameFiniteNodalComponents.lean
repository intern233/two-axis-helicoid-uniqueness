import TwoAxisHelicoid.PaperEveryNodalDomainOnTheClosedMaterialStripRestrictsToAtMostOneInteriorDomain
import TwoAxisHelicoid.PaperOpenRealCoordinateLineParametrization
import TwoAxisHelicoid.PrescribedPlanarSchoenflies
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology unitInterval

/-- The actual open interior of the closed polar material half-strip is
a copy of the whole plane. The ranges and boundary inequalities are in
the original closed-strip coordinates. -/
theorem the_open_material_polar_parameter_strip_is_homeomorphic_to_the_whole_plane
    (B:ℝ):Nonempty (Schoenflies.Plane ≃ₜ openMaterialPolarStrip B):=by
  have ha:IsConnected (Ioo (0:ℝ) 1):=isConnected_Ioo zero_lt_one
  have hb:IsConnected (Ioi B):=isConnected_Ioi
  let _:=isConnected_iff_connectedSpace.mp ha
  let _:=isConnected_iff_connectedSpace.mp hb
  obtain ⟨a⟩:=open_real_coordinate_gives_real_line (isOpen_Ioo (a:=(0:ℝ)) (b:=1)).isOpenEmbedding_subtypeVal
  obtain ⟨b⟩:=open_real_coordinate_gives_real_line (isOpen_Ioi (a:=B)).isOpenEmbedding_subtypeVal
  let Z:=Ioo (0:ℝ) 1 × Ioi B
  let forward:Z→ openMaterialPolarStrip B:=fun x=>⟨(⟨x.1.val,x.1.property.1.le,x.1.property.2.le⟩,⟨x.2.val,(show B<(x.2:ℝ) from x.2.property).le⟩),x.1.property.1,x.1.property.2,x.2.property⟩
  let back:openMaterialPolarStrip B→Z:=fun p=>(⟨p.val.1.val,p.property.1,p.property.2.1⟩,⟨p.val.2.val,p.property.2.2⟩)
  have fs:Continuous forward:=by dsimp [forward,Z];fun_prop
  have bs:Continuous back:=by dsimp [back,Z];fun_prop
  let h:Z ≃ₜ openMaterialPolarStrip B:={toFun:=forward,invFun:=back,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,continuous_toFun:=fs,continuous_invFun:=bs}
  exact ⟨((Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.trans Complex.equivRealProdCLM.toHomeomorph).trans (a.prodCongr b)).trans h⟩

/-- Restricting to the image of an embedding and changing its plane
coordinates transports the actual connected components of an arbitrary
set, preserving the finiteness of their family. -/
theorem finitely_many_ambient_components_in_the_range_of_an_embedding_remain_finite_in_its_parameters
    {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y](f:X→Y)(emb:IsEmbedding f)
    (U:Set Y)(covered:U⊆range f)(fin:(connectedComponentIn U '' U).Finite):
    (connectedComponentIn (f ⁻¹' U) '' (f ⁻¹' U)).Finite:=by
  have eq(x:X)(hx:f x∈U):connectedComponentIn (f ⁻¹' U) x=f ⁻¹' connectedComponentIn U (f x):=by
    apply Subset.antisymm
    · intro z hz
      have im:=emb.continuous.continuousOn.image_connectedComponentIn_subset (show x∈f ⁻¹' U from hx)
      rw [image_preimage_eq_of_subset covered] at im
      exact im (mem_image_of_mem f hz)
    · have inside:connectedComponentIn U (f x)⊆range f:=(connectedComponentIn_subset _ _).trans covered
      have pc:IsPreconnected (f ⁻¹' connectedComponentIn U (f x)):=by
        apply emb.isInducing.isPreconnected_image.mp
        rw [image_preimage_eq_of_subset inside]
        exact isPreconnected_connectedComponentIn
      exact pc.subset_connectedComponentIn (mem_connectedComponentIn hx) (preimage_mono (connectedComponentIn_subset U (f x)))
  apply (fin.image (fun A:Set Y=>f ⁻¹' A)).subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨connectedComponentIn U (f x),mem_image_of_mem _ hx,(eq x hx).symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_open_material_polar_parameter_strip_is_homeomorphic_to_the_whole_plane
#print axioms TwoAxisHelicoid.Paper.finitely_many_ambient_components_in_the_range_of_an_embedding_remain_finite_in_its_parameters
