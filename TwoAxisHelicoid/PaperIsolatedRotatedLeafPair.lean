import TwoAxisHelicoid.PaperIsolatedHalfspaceDiskHeightRange
import TwoAxisHelicoid.PaperHalfspaceDiskLevelEscape
import TwoAxisHelicoid.PaperHalfspaceLeafThirdHalfturnDisjoint

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- In an isolated-origin two-axis blowdown the distinguished sheet and its
third-axis half-turn are two distinct actual leaves. Both have unbounded
intersections with every positive-height plane in their respective frames. -/
theorem isolated_origin_forces_two_disjoint_rotated_leaves_with_unbounded_plane_sections
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (positive:∀ j,0<a j) (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0) :
    ∃ (n m x:E3),(n=e1 ∨ n=coordinateToEuclidean ![0,1,0] ∨ n=e3) ∧
      (m=n ∨ m= -n) ∧ IsFlatBlowdownPlane A n 0 ∧ x∈L \ S ∧
      (∀ y∈A.leaf x,0 < inner ℝ y m ∧ ¬HasDoubleNormalSheets s N a l S L y) ∧
      (¬∃ k:E3,‖k‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) k=0) ∧
      A.leaf (halfTurnY_E3 x)=halfTurnY_E3 '' A.leaf x ∧
      Disjoint (A.leaf x) (A.leaf (halfTurnY_E3 x)) ∧
      (∀ t:ℝ,0<t → ∀ R:ℝ,∃ y∈A.leaf x,inner ℝ y m=t ∧ R<‖y‖) ∧
      (∀ t:ℝ,0<t → ∀ R:ℝ,∃ y∈A.leaf (halfTurnY_E3 x),inner ℝ y (halfTurnY_E3 m)=t ∧ R<‖y‖) := by
  obtain ⟨n,m,x,coord,sign,flat,reg,side,nf,h,Z,agree,_,surj,_,_,hp,_,proper⟩ :=
    isolated_origin_produces_proper_halfspace_disk_meeting_every_positive_level s horizontal vertical
      finer positive shrinks A iso blowup regular hits outside N nc unit orth
  obtain ⟨_,_,lx,lz,_,sx,sz,_⟩:=paper_two_axis_blowdown_symmetry s horizontal vertical a positive blowup regular hits outside
  obtain ⟨_,_,leafX,leafZ⟩:=two_axis_blowdown_halfTurn_equivariance s horizontal vertical A lx lz sx sz
  have moved : A.leaf (halfTurnY_E3 x)=halfTurnY_E3 '' A.leaf x := by
    rw [←halfTurnX_comp_halfTurnZ_E3,←leafX,←leafZ,image_image]
    exact image_congr fun z _=>halfTurnX_comp_halfTurnZ_E3 z
  have um : ‖m‖=1 := by rcases sign with rfl|rfl; exact flat.1; simpa using flat.1
  have negX:halfTurnY_E3 e1= -e1:=by
    rw [e1,halfTurnY_E3_coord,←map_neg]
    congr 1
    ext i
    fin_cases i <;> norm_num [halfTurnY]
  have negZ:halfTurnY_E3 e3= -e3:=by
    rw [e3,halfTurnY_E3_coord,←map_neg]
    congr 1
    ext i
    fin_cases i <;> norm_num [halfTurnY]
  have separated:Disjoint (A.leaf x) (A.leaf (halfTurnY_E3 x)) := by
    rw [moved]
    by_cases axial:n=coordinateToEuclidean ![0,1,0]
    · exact two_axis_single_leaf_on_side_of_axial_plane_disjoint_third_halfturn s horizontal vertical
        finer shrinks A reg regular hits N nc unit orth (fun y hy=>(side y hy).2) um (axial ▸ sign)
        (fun y hy=>(side y hy).1)
    · have negN:halfTurnY_E3 n= -n :=by rcases coord with rfl|e|rfl;exact negX;exact (axial e).elim;exact negZ
      have negM:halfTurnY_E3 m= -m:=by rcases sign with rfl|rfl;exact negN;rw [map_neg,negN]
      apply Set.disjoint_left.mpr
      rintro _ hy ⟨y,yin,rfl⟩
      have above:0 < inner ℝ (halfTurnY_E3 y) m := (side _ hy).1
      have below:0 < inner ℝ (halfTurnY_E3 y) (-m) := by
        rw [←negM,halfTurnY_E3.inner_map_map]
        exact (side y yin).1
      rw [inner_neg_right] at below
      linarith
  have sections(t:ℝ)(ht:0<t)(R:ℝ):∃ y∈A.leaf x,inner ℝ y m=t ∧ R<‖y‖:=by
    obtain ⟨w,hit,far⟩:=proper_open_halfspace_disk_each_positive_level_unbounded m hp proper surj t ht R
    refine ⟨(h w).position,(h w).mem_leaf,?_⟩
    rw [agree]
    exact ⟨hit,far⟩
  refine ⟨n,m,x,coord,sign,flat,reg,side,nf,moved,separated,sections,?_⟩
  intro t ht R
  obtain ⟨y,hy,atT,far⟩:=sections t ht R
  rw [moved]
  refine ⟨halfTurnY_E3 y,mem_image_of_mem _ hy,?_,?_⟩
  · rwa [halfTurnY_E3.inner_map_map]
  · rwa [halfTurnY_E3.norm_map]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_origin_forces_two_disjoint_rotated_leaves_with_unbounded_plane_sections
