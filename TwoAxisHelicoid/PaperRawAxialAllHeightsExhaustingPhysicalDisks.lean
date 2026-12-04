import TwoAxisHelicoid.PaperGivenAxialLeafSeparatorAnchors
import TwoAxisHelicoid.PaperOpenHalfspaceLeafHeightRange
import TwoAxisHelicoid.PaperRawAnchoredSeparatorExhaustion
import TwoAxisHelicoid.PaperSameFilterPhysicalBoundaryExhaustion
import TwoAxisHelicoid.TwoAxisUnconditionalCM4

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Manifold Topology Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The axial-plane branch produces the full-height nonflat single leaf and
exhausting actual separating disks on the original ultrafilter together.
In particular both the support barrier and the terminal obstruction apply
to exactly the leaf accompanying the chosen sequence. -/
theorem raw_isolated_axial_plane_yields_full_height_leaf_and_exhausting_closed_disks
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
      ({y:E3|inner ℝ y m=0}⊆closure (A.leaf x)) ∧
      (∀ t:ℝ,0<t → ∃ y∈A.leaf x,inner ℝ y m=t) ∧
      ∃ (C:Set E3) (Y:ℕ→PhysicalClosedHeightDisk (innerSL ℝ m)) (p:ℕ→cm1OpenDisk 1),
        IsCompact C ∧ C⊆{v:E3|0 < inner ℝ v m} ∧ (∀ j,(Y j).X (p j)∈C) ∧
        (∀ᶠ j in (l:Filter ℕ),∀ z∈cm1OpenDisk 1,(Y j).X z∉range (fun w:s.carrier=>a j • coordinateToEuclidean (s.position w))) ∧
        ∀ E:Set E3,IsCompact E → E⊆{v:E3|0 < inner ℝ v m} → ∀ᶠ j in (l:Filter ℕ),
          ∀ w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉E := by
  obtain ⟨n,m,x,_,sign,f,reg,side,nf,full,closed,_⟩:=
    isolated_origin_produces_simply_connected_single_leaf_on_full_coordinate_plane s horizontal vertical
      finer A.positive shrinks A iso blowup regular hits outside N nc unit orth
  have nsign:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate
    s a shrinks finer A blowup regular hits outside f flat
  have ms:m=coordinateToEuclidean ![0,1,0] ∨ m= -coordinateToEuclidean ![0,1,0]:=by
    rcases sign with rfl|rfl
    · exact nsign
    · rcases nsign with rfl|rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
  have um:‖m‖=1:=by rcases sign with rfl|rfl;exact f.1;simpa using f.1
  let _:=A.intrinsicLeafTopology reg
  have fullm:{v:E3|inner ℝ v m=0}⊆closure (A.leaf x):=by
    rcases sign with rfl|rfl
    · exact full
    · simpa only [inner_neg_right,neg_eq_zero] using full
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let H: Set E3:={v:E3|0 < inner ℝ v m}
  have pos (q:IntrinsicBlowdownLeaf A x):X q∈H:=(side _ q.mem_leaf).1
  have image:range X=A.leaf x:=by
    ext v
    exact ⟨fun ⟨q,eq⟩=>eq ▸ q.mem_leaf,fun hv=>⟨⟨v,hv⟩,rfl⟩⟩
  have emb:IsEmbedding X:=A.single_leaf_position_isEmbedding finer reg (fun y hy=>regular y hy.2) hits N nc unit orth (fun y hy=>(side y hy).2)
  have closedR:IsClosed (range (H.codRestrict X pos)):=by
    have eq:range (H.codRestrict X pos)=(Subtype.val:H→E3) ⁻¹' closure (A.leaf x):=by
      ext v
      constructor
      · rintro ⟨q,rfl⟩
        exact subset_closure q.mem_leaf
      · intro hv
        obtain ⟨q,eq⟩:=image ▸ closed (v:E3) hv v.2
        exact ⟨q,Subtype.ext eq⟩
    rw [eq]
    exact isClosed_closure.preimage continuous_subtype_val
  have prop:IsProperMap (H.codRestrict X pos):=IsClosedEmbedding.isProperMap ⟨emb.codRestrict H pos,closedR⟩
  have allh:=A.proper_open_halfspace_leaf_realizes_positive_heights reg m um (fun y hy=>(side y hy).1) (fullm (by simp)) prop
  obtain ⟨K,y,z,kc,conn,sub,yk,zk,_,margin⟩:=compact_separator_anchors_on_given_single_axial_leaf
    s horizontal vertical finer shrinks A iso regular hits outside N nc unit orth reg um ms side fullm
  have ks:K⊆L \ S:=sub.trans (A.leaf_subset_regular reg)
  obtain ⟨C,compact,inside,disks⟩:=raw_single_compact_anchors_give_exhausting_morrey_separators
    s horizontal vertical finer shrinks A kc conn ks (fun y hy=>regular y (ks hy).2) (fun y hy=>hits y (ks hy).1)
    N nc unit orth (fun y hy=>(side y (sub hy)).2) um ms (fun y hy=>(side y (sub hy)).1) yk zk margin
  obtain ⟨Y,p,start,avoid,escape⟩:=same_filter_exhausting_closed_physical_disks_of_morrey_windows finer m _ disks
  exact ⟨m,x,ms,reg,side,nf,fullm,allh,C,Y,p,compact,inside,start,avoid,escape⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_axial_plane_yields_full_height_leaf_and_exhausting_closed_disks
