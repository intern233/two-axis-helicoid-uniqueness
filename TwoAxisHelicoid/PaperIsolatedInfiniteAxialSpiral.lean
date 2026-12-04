import TwoAxisHelicoid.PaperInfiniteAxialSpiral
import TwoAxisHelicoid.PaperLeafPrescribedNormalLifts
import TwoAxisHelicoid.PaperIsolatedSimplyConnectedFullPlane
import TwoAxisHelicoid.TwoAxisUnconditionalCM4
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- In the axial support-plane case of an actual isolated-origin blowdown,
there is a nonflat multiplicity-one leaf containing an infinite connected
spiral around every circle. Successive half-turns tend uniformly to the
support plane, and the full spiral can be confined to any height strip. -/
theorem isolated_axial_plane_forces_infinite_spirals_with_uniform_zero_height_limit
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
      ∀ R:ℝ,0<R → ∀ ε:ℝ,0<ε → ∃ (b:Bool) (F:ℕ→C(unitInterval,ℝ)),
        (∀ n,F (n+1) 0=F n 1) ∧ StrictAnti (fun n=>F n 0) ∧
        (∀ n t,0<F n t ∧ F n t<ε ∧ axialHalfturnArc R b n.bodd t+F n t • m∈A.leaf x) ∧
        ∀ e:ℝ,0<e → ∀ᶠ n in atTop,∀ t,F n t<e := by
  obtain ⟨n,m,x,_,sign,f,reg,side,nonflat,full,closed,_⟩:=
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
  intro R rp
  have plane(b r:Bool)(t:unitInterval):inner ℝ (axialHalfturnArc R b r t) m=0:=by
    rcases ms with rfl|rfl
    · exact axialHalfturnArc_horizontal R b r t
    · rw [inner_neg_right,axialHalfturnArc_horizontal,neg_zero]
  have avoids(b r:Bool)(t:unitInterval):axialHalfturnArc R b r t∉S:=fun hh=>axialHalfturnArc_avoids_origin rp b r t (iso hh)
  have contact:axialHalfturnArc R false false 0∈closure (A.leaf x):=by
    apply full
    change inner ℝ _ n=0
    rcases nsign with rfl|rfl
    · exact axialHalfturnArc_horizontal R false false 0
    · rw [inner_neg_right,axialHalfturnArc_horizontal,neg_zero]
  exact separated_halfturn_lifts_form_infinite_spiral R um fixed disj closed (fun b=>plane b false 0)
    (A.one_sided_leaf_lifts_normal_to_every_support_plane_path finer reg regular hits outside m um
      (fun y hy=>(side y hy).1) _ (plane false false) (avoids false false) contact)
    (fun i=>A.one_sided_leaf_lifts_normal_from_every_low_start finer reg regular hits outside m um
      (fun y hy=>(side y hy).1) _ (plane i.1 i.2) (avoids i.1 i.2))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_axial_plane_forces_infinite_spirals_with_uniform_zero_height_limit
