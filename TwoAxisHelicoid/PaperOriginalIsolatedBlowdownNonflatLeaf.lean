import TwoAxisHelicoid.PaperIndividuallyFlatLeavesFillPlanes
import TwoAxisHelicoid.PaperTwoAffinePlanesMeetOffOrigin
import TwoAxisHelicoid.PaperOriginalIsolatedSingularityNoCommonPlane
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- A single isolated-origin blowdown has a genuinely nonflat regular
leaf. The assertion does not assume classification of stable leaves,
properness of a limiting leaf, transverse continuity of tangent planes,
a globally fixed leaf direction, or a foliation of space by planes. -/
theorem raw_isolated_origin_blowdown_has_nonflat_leaf (s:PaperSurface)
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0)) {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    ∃ x∈L \ S, ¬∃ n:E3,‖n‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,n⟫_ℝ=0 := by
  classical
  by_contra h
  have flat (u:E3) (hu:u∈L \ S) : ∃ n:E3, ‖n‖=1 ∧
      ∀ z∈A.leaf u,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,n⟫_ℝ=0 := by
    by_contra none
    exact h ⟨u,hu,none⟩
  obtain ⟨x,hx,off⟩:=raw_isolated_origin_blowdown_has_off_plane_limit s horizontal vertical a A.positive shrinks S L iso regular outside
  have xr:x∈L \ S:=⟨hx,fun hin=>off (congrArg (fun p:E3=>p 1) (show x=0 from iso hin))⟩
  obtain ⟨n,un,orthX⟩:=flat x xr
  have cnt:S.Countable := (countable_singleton (0:E3)).mono iso
  have P:=raw_individually_flat_leaf_fills_its_plane finer A regular flat xr un orthX (cnt.mono inter_subset_left)
  apply raw_isolated_origin_not_single_constant_regular_plane s horizontal vertical a shrinks finer A iso regular outside n un
  intro y yr v tv
  by_contra cross
  obtain ⟨m,um,om⟩:=flat y yr
  have Q:=raw_individually_flat_leaf_fills_its_plane finer A regular flat yr um om (cnt.mono inter_subset_left)
  obtain ⟨z,nonzero,zm,zn⟩:=affine_planes_meet_off_origin_of_transverse_direction x y m n (coordinateToEuclidean v) um
    (om y (A.mem_leaf_self y) v tv) cross
  have notS:z∉S:=fun hz=>nonzero (iso hz)
  have zp:z∈A.leaf x:=P.symm ▸ ⟨zn,notS⟩
  have zq:z∈A.leaf y:=Q.symm ▸ ⟨zm,notS⟩
  rcases A.leaf_eq_or_disjoint x y with eq|dis
  · exact cross (orthX y (eq.symm ▸ A.mem_leaf_self y) v tv)
  · exact Set.disjoint_left.mp dis zp zq
end
end TwoAxisHelicoid.Paper
