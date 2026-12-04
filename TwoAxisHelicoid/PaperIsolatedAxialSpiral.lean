import TwoAxisHelicoid.PaperOrderedHalfturnLifts
import TwoAxisHelicoid.PaperAxialPlaneCircle
import TwoAxisHelicoid.PaperIsolatedSimplyConnectedFullPlane
import TwoAxisHelicoid.TwoAxisUnconditionalCM4
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- When the supporting plane contains both original axes, the isolated
origin forces a single nonflat leaf above that plane with arbitrarily many
strictly ordered half-turns above each circle at arbitrarily small height. -/
theorem isolated_axial_plane_forces_arbitrarily_long_strictly_ordered_spirals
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
      ∀ R:ℝ,0<R → ∀ k:ℕ,0<k → ∀ ε:ℝ,0<ε →
        ∃ h:C(unitInterval,ℝ),
          (∀ t,0<h t ∧ h t<ε ∧ axialPlaneCircle R k t+h t • m∈A.leaf x) ∧
          ((∀ u v:unitInterval,(v:ℝ)=(u:ℝ)+(k:ℝ)⁻¹ → h u<h v) ∨
            (∀ u v:unitInterval,(v:ℝ)=(u:ℝ)+(k:ℝ)⁻¹ → h v<h u)) := by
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
  intro R rp k kp ε ep
  let β:=axialPlaneCircle R k
  have support(t:unitInterval):inner ℝ (β t) (coordinateToEuclidean ![0,1,0])=0:=axialPlaneCircle_horizontal R k t
  have plane(t:unitInterval):inner ℝ (β t) m=0:=by rcases ms with rfl|rfl;exact support t;rw [inner_neg_right,support,neg_zero]
  have contact:β 0∈closure (A.leaf x):=by
    apply full
    change inner ℝ (β 0) n=0
    rcases nsign with rfl|rfl
    · exact support 0
    · rw [inner_neg_right,support,neg_zero]
  obtain ⟨h,lift⟩:=A.one_sided_leaf_lifts_normal_to_every_support_plane_path finer reg regular hits outside
    m um (fun y hy=>(side y hy).1) β plane (fun t hs=>axialPlaneCircle_avoids_origin rp k t (iso hs)) contact ε ep
  refine ⟨h,lift,disjoint_rotated_leaf_orders_all_halfturn_heights fixed disj β h (fun t=>(lift t).2.2)
    (inv_pos.mpr (by exact_mod_cast kp)) (axialPlaneCircle_halfturn R kp)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_axial_plane_forces_arbitrarily_long_strictly_ordered_spirals
