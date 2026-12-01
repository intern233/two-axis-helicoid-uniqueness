import TwoAxisHelicoid.SimplyConnectedScalarSeparation
import TwoAxisHelicoid.ConnectedPlaneComplementDisk
import Mathlib.Analysis.Convex.Contractible

namespace TwoAxisHelicoid
open Set Metric Topology Bornology

/-- A compact connected subset of an open plane set admits a bounded
simply connected neighborhood whose frontier still lies in that open
set. The neighborhood is constructed by taking a relatively compact
connected neighborhood and filling its bounded complementary pieces.
The interior need not remain in the prescribed open set. -/
theorem compact_connected_filled_plane_neighborhood {K U : Set ℂ}
    (compactK : IsCompact K) (connectedK : IsConnected K)
    (openU : IsOpen U) (inside : K⊆U) :
    ∃ F : Set ℂ, IsOpen F ∧ IsConnected F ∧ IsCompact (closure F) ∧
      K⊆F ∧ frontier F⊆U ∧ IsSimplyConnected F := by
  obtain ⟨x,xK⟩ := connectedK.nonempty
  let S := connectedComponentIn U x
  have openS : IsOpen S := openU.connectedComponentIn
  have xS : x∈S := mem_connectedComponentIn (inside xK)
  have connectedS : IsConnected S := ⟨⟨x,xS⟩,isPreconnected_connectedComponentIn⟩
  have inS : K⊆S := connectedK.isPreconnected.subset_connectedComponentIn xK inside
  let i := (Subtype.val : S → ℂ)
  let K' := i ⁻¹' K
  have imageK : i '' K'=K := image_preimage_eq_of_subset
    (fun z hz => ⟨⟨z,inS hz⟩,rfl⟩)
  have compactK' : IsCompact K' := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    (imageK.symm ▸ compactK)
  let _ : LocallyCompactSpace S := openS.locallyCompactSpace
  let _ : LocallyConnectedSpace S := openS.locallyConnectedSpace
  let _ : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp
    (openS.isConnected_iff_isPathConnected.mp connectedS)
  obtain ⟨V,openV,connectedV,compactV,_,containsK⟩ :=
    compact_in_connected_open_neighborhood (⟨x,xS⟩ : S) compactK'
  let A := i '' V
  let B := i '' closure V
  have compactB : IsCompact B := compactV.image continuous_subtype_val
  have openA : IsOpen A := openS.isOpenEmbedding_subtypeVal.isOpenMap V openV
  have connectedA : IsConnected A := connectedV.image i continuous_subtype_val.continuousOn
  have closureAB : closure A⊆B := closure_minimal (image_mono subset_closure) compactB.isClosed
  have inU : B⊆U := by
    rintro z ⟨w,hw,rfl⟩
    exact connectedComponentIn_subset U x w.2
  have KtoA : K⊆A := by
    intro z hz
    exact ⟨⟨z,inS hz⟩,containsK hz,rfl⟩
  have boundedA : IsBounded A := compactB.isBounded.subset (image_mono subset_closure)
  let F := boundedPlaneFill A
  obtain ⟨AtoF,boundedF,complementF,openFill,connectedFill⟩ :=
    boundedPlaneFill_properties boundedA
  have openF : IsOpen F := openFill openA
  have connectedF : IsConnected F := connectedFill openA connectedA
  have boundary : frontier F⊆U := by
    obtain ⟨R,bound⟩ := boundedA.exists_norm_le
    let T := max R 0
    have far : T<‖((T+1 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_of_nonneg (by dsimp [T]; linarith [le_max_right R 0])]
      linarith
    have filled := (boundedPlaneFill_eq_exterior (le_max_right R 0)
      (fun z hz => (bound z hz).trans (le_max_left R 0)) far).1
    change frontier (boundedPlaneFill A)⊆U
    rw [filled]
    exact (frontier_fillAwayFrom_subset openA _).trans
      (frontier_subset_closure.trans (closureAB.trans inU))
  obtain ⟨e⟩ := bounded_connected_plane_complement_open_disk
    openF connectedF boundedF complementF
  let _ : ContractibleSpace complexUnitDisk := (convex_ball (0 : ℂ) 1).contractibleSpace
    ⟨0,by simp⟩
  have simply : IsSimplyConnected F := e.toHomotopyEquiv.simplyConnectedSpace
  exact ⟨F,openF,connectedF,boundedF.isCompact_closure,KtoA.trans AtoF,boundary,simply⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_connected_filled_plane_neighborhood
