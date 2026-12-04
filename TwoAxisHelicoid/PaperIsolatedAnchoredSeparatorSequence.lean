import TwoAxisHelicoid.PaperIsolatedAxialSeparatorAnchors
import TwoAxisHelicoid.PaperRawAnchoredSeparatorExhaustion
import TwoAxisHelicoid.PaperPositiveHalfspaceExhaustion
import TwoAxisHelicoid.PaperIncreasingUltrafilterSelection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The actual raw axial isolated-origin branch forces smooth Morrey
separator disks on a strictly increasing subsequence of the original
homothetic surfaces. They all hit a fixed compact anchor in the positive
halfspace and their genuine boundaries exit every compact subset of it. -/
theorem isolated_axial_plane_produces_exhausting_anchored_stable_separator_sequence
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (flat:IsFlatBlowdownPlane A (coordinateToEuclidean ![0,1,0]) 0) :
    ∃ (m x:E3), (m=coordinateToEuclidean ![0,1,0] ∨ m= -coordinateToEuclidean ![0,1,0]) ∧
      x∈L \ S ∧ (∀ y∈A.leaf x,0 < inner ℝ y m ∧ ¬HasDoubleNormalSheets s N a l S L y) ∧
      (¬∃ k:E3,‖k‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) k=0) ∧
      ∃ (C:Set E3) (i:ℕ→ℕ) (c:ℕ→E3) (R r tol:ℕ→ℝ),
        IsCompact C ∧ C⊆{v:E3|0 < inner ℝ v m} ∧ StrictMono i ∧
        (∀ n,0<tol n ∧ closedBall (c n) (R n)⊆{v:E3|0 < inner ℝ v m} ∧
          HasAnchoredMorreySeparator (range (fun p:s.carrier=>a (i n) • coordinateToEuclidean (s.position p)))
            (c n) (R n) (r n) (tol n) C) ∧
        (∀ E:Set E3,IsCompact E → E⊆{v:E3|0 < inner ℝ v m} → ∀ᶠ n in atTop,E⊆ball (c n) (r n-tol n)) := by
  obtain ⟨m,x,axis,reg,side,nf,K,y,z,kc,conn,sub,yk,zk,_,margin⟩:=isolated_axial_plane_gives_compact_single_leaf_separator_anchors
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth flat
  have ks:K⊆L \ S:=sub.trans (A.leaf_subset_regular reg)
  have um:‖m‖=1:=by rcases axis with rfl|rfl;exact flat.1;simpa using flat.1
  obtain ⟨C,compact,inside,disks⟩:=raw_single_compact_anchors_give_exhausting_morrey_separators
    s horizontal vertical finer shrinks A kc conn ks (fun y hy=>regular y (ks hy).2) (fun y hy=>hits y (ks hy).1)
    N nc unit orth (fun y hy=>(side y (sub hy)).2) um axis (fun y hy=>(side y (sub hy)).1) yk zk margin
  choose c r b tol pos cl escape large using fun n=>disks (positiveHalfspaceCore m n)
    (positiveHalfspaceCore_compact m n) (positiveHalfspaceCore_inside m n)
  obtain ⟨i,mono,good⟩:=strictly_increasing_selection_from_large_sets finer _ large
  choose R bounds sep using good
  refine ⟨m,x,axis,reg,side,nf,C,i,c,R,r,tol,compact,inside,mono,
    fun n=>⟨pos n,(closedBall_subset_closedBall (bounds n).2.le).trans (cl n),sep n⟩,?_⟩
  intro E ec es
  filter_upwards [positiveHalfspaceCore_contains_compacts ec es] with n insideCore
  exact insideCore.trans (fun v hv=>escape n (Or.inl hv))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_axial_plane_produces_exhausting_anchored_stable_separator_sequence
