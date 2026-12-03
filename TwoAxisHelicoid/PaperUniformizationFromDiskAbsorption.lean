import TwoAxisHelicoid.PaperCompactDiskAbsorptionUniformization

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff

/-- A compact loop lives in one disk, so its filling there remains a
filling in the original space. Finite sets give path connectedness. -/
theorem simply_connected_of_disk_absorption {M:Type*} [TopologicalSpace M] (p:M)
    (absorb:∀ K:Set M,IsCompact K→∃ U:Opens M,K⊆(U:Set M) ∧ Nonempty (U ≃ₜ ℂ)):
    SimplyConnectedSpace M := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  constructor
  · refine ⟨⟨p⟩,fun x y=>?_⟩
    obtain ⟨U,inside,⟨T⟩⟩:=absorb {x,y} (isCompact_singleton.insert x)
    let _ : ContractibleSpace U:=T.contractibleSpace
    let x' : U:=⟨x,inside (by simp)⟩
    let y' : U:=⟨y,inside (by simp)⟩
    exact ⟨(PathConnectedSpace.somePath x' y').map continuous_subtype_val⟩
  · intro x γ
    obtain ⟨U,inside,⟨T⟩⟩:=absorb (range γ) (isCompact_range γ.continuous)
    have conn:IsSimplyConnected (U:Set M):=by
      let _ : ContractibleSpace U:=T.contractibleSpace
      exact (inferInstance : SimplyConnectedSpace U)
    obtain ⟨F,_⟩:=(isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp conn).2 x γ
      (fun t=>inside (mem_range_self t))
    exact ⟨F⟩

/-- The conformal plane/disk alternative under compact disk absorption, with
simple connectivity and the univalent analytic coordinate both derived. -/
theorem plane_or_disk_of_compact_disk_absorption {M:Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] (p:M)
    (absorb:∀ K:Set M,IsCompact K→∃ U:Opens M,K⊆(U:Set M) ∧ Nonempty (U ≃ₜ ℂ)):
    Nonempty (Diffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) M ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) M RiemannUnitDisk ω) := by
  let _ := simply_connected_of_disk_absorption p absorb
  obtain ⟨f,inj,hol⟩:=univalent_from_compact_coordinates p (compact_plane_coordinates_of_disk_absorption absorb)
  obtain ⟨S,D,_⟩:=biholomorphic_coordinate_range inj (univalent_surface_local_biholomorphism hol inj)
  by_cases entire:(S:Set ℂ)=univ
  · have sur:Surjective (Subtype.val:S→ℂ):=fun z=>
      ⟨⟨z,by change z∈(S:Set ℂ);rw [entire];exact mem_univ z⟩,rfl⟩
    exact Or.inl ⟨D.trans ((open_complex_subdomain_local_biholomorphism S).diffeomorphOfBijective ⟨Subtype.val_injective,sur⟩)⟩
  · have conn:SimplyConnectedSpace S:=D.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance
    obtain ⟨H,_⟩:=simply_connected_plane_disk_biholomorphism S conn entire (D p)
    exact Or.inr ⟨D.trans H⟩

end TwoAxisHelicoid.Paper
