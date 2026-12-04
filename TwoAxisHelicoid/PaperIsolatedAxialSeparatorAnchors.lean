import TwoAxisHelicoid.PaperOrderedHalfturnLifts
import TwoAxisHelicoid.PaperAxialHalfturnArcs
import TwoAxisHelicoid.PaperIsolatedSimplyConnectedFullPlane
import TwoAxisHelicoid.TwoAxisUnconditionalCM4
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- In the axial isolated-origin case, the original multiplicity-one leaf
has a connected compact piece with a lower point vertically underneath a
rotated point of the same piece. Their closed distance ball is strictly
inside the open halfspace, providing fixed anchors for disk separation. -/
theorem isolated_axial_plane_gives_compact_single_leaf_separator_anchors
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
      ∃ (K:Set E3) (y z:E3),IsCompact K ∧ IsPreconnected K ∧ K⊆A.leaf x ∧ y∈K ∧ z∈K ∧
        halfTurnY_E3 z∉A.leaf x ∧ dist (halfTurnY_E3 z) y < inner ℝ (halfTurnY_E3 z) m := by
  obtain ⟨n,m,x,_,sign,f,reg,side,nonflat,full,_,_⟩:=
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
  have ry:halfTurnY_E3 (coordinateToEuclidean ![0,1,0])=coordinateToEuclidean ![0,1,0]:=by
    rw [halfTurnY_E3_coord]
    congr 1
    ext i
    fin_cases i <;> norm_num [halfTurnY]
  have fixed:halfTurnY_E3 m=m:=by rcases ms with rfl|rfl;exact ry;rw [map_neg,ry]
  have disj:=two_axis_single_leaf_on_side_of_axial_plane_disjoint_third_halfturn s horizontal vertical
    finer shrinks A reg regular hits N nc unit orth (fun y hy=>(side y hy).2) um ms (fun y hy=>(side y hy).1)
  refine ⟨m,x,ms,reg,side,nonflat,?_⟩
  let p:=axialHalfturnArc 1 false false 0
  let q:=halfTurnY_E3 p
  have fixq:q=axialHalfturnArc 1 false true 0:=(axialHalfturnArc_toggle 1 false false 0).symm
  have pp:inner ℝ p m=0:=by
    rcases ms with rfl|rfl
    · exact axialHalfturnArc_horizontal 1 false false 0
    · rw [inner_neg_right];change -inner ℝ (axialHalfturnArc 1 false false 0) _=0;rw [axialHalfturnArc_horizontal,neg_zero]
  have qp:inner ℝ q m=0:=by
    calc
      _=inner ℝ (halfTurnY_E3 p) (halfTurnY_E3 m):=by rw [fixed]
      _=inner ℝ p m:=halfTurnY_E3.inner_map_map _ _
      _=0:=pp
  have fullm:{y:E3|inner ℝ y m=0}⊆closure (A.leaf x):=by
    rcases sign with rfl|rfl
    · exact full
    · simpa only [inner_neg_right,neg_eq_zero] using full
  have fiber(v:E3)(flatv:inner ℝ v m=0)(nz:v≠0)(u:ℝ)(up:0<u):
      ∃ h:ℝ,0<h ∧ h<u ∧ v+h • m∈A.leaf x:=by
    obtain ⟨h,hit⟩:=A.one_sided_leaf_lifts_normal_to_every_support_plane_path finer reg regular hits outside m um
      (fun y hy=>(side y hy).1) (ContinuousMap.const unitInterval v) (fun _=>flatv) (fun _ hs=>nz (iso hs)) (fullm flatv) u up
    exact ⟨h 0,hit 0⟩
  have pn:p≠0:=axialHalfturnArc_avoids_origin (R:=1) zero_lt_one false false 0
  have qn:q≠0:=by rw [fixq];exact axialHalfturnArc_avoids_origin zero_lt_one false true 0
  obtain ⟨b,bp,_,bz⟩:=fiber q qp qn 1 zero_lt_one
  obtain ⟨a,ap,ab,ay⟩:=fiber p pp pn b bp
  let y:=p+a • m
  let z:=q+b • m
  obtain ⟨γ,inc⟩:=(A.leaf_isPathConnected x).joinedIn y ay z bz
  have rot:halfTurnY_E3 z=p+b • m:=by dsimp [z,q];rw [map_add,map_smul,thirdHalfturn_involutive,fixed]
  have height:inner ℝ (halfTurnY_E3 z) m=b:=by rw [rot,inner_add_left,pp,real_inner_smul_left,real_inner_self_eq_norm_sq,um];ring
  refine ⟨range γ,y,z,isCompact_range γ.continuous,(isConnected_range γ.continuous).isPreconnected,?_,
    γ.source_mem_range,γ.target_mem_range,fun inLeaf=>Set.disjoint_left.mp disj inLeaf ⟨z,bz,rfl⟩,?_⟩
  · rintro _ ⟨t,rfl⟩;exact inc t
  · rw [height,rot,dist_eq_norm]
    change ‖p+b • m-(p+a • m)‖<b
    rw [show p+b • m-(p+a • m)=(b-a) • m by rw [sub_smul];abel,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ab),um,mul_one]
    linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_axial_plane_gives_compact_single_leaf_separator_anchors
