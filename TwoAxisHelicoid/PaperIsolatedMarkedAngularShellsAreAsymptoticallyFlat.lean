import TwoAxisHelicoid.PaperIsolatedCoordinateHalfspacesHaveTwoIdealLabels
import TwoAxisHelicoid.PaperCompactAreaMaterialSamplesFromSpatialLimits
import TwoAxisHelicoid.PaperEquatorOriginalNormalWitness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- Outside two exceptional ideal labels every true material point of each
fixed compact annulus tends uniformly to the central plane in position
and in unoriented Gauss normal, with no bound on its material multiplicity. -/
theorem isolated_coordinate_blowdown_all_other_ideal_angles_flatten_uniformly
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    (d:OpenPartialHomeomorph M ℂ)(hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ){r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (escape:∀ K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (iso:P⊆{0})
    (blowup : ∀ x ∈ P, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉P,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (m:E3)(axis:m=e1∨m=e3)(flat:IsFlatBlowdownPlane A m 0) :
    ∃u v:RoundEndIdealCircle r,u≠v ∧ ∀C:Set ℂ,IsClosed C → (u:ℂ)∉C → (v:ℂ)∉C →
    ∀K:Set E3,IsCompact K → (0:E3)∉K → ∀ε>0,∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈K → d (j q)∈C →
      |inner ℝ (a i • coordinateToEuclidean (s.position q)) m|<ε ∧
      (‖N (coordinateToEuclidean (s.position q))-m‖<ε ∨ ‖N (coordinateToEuclidean (s.position q))+m‖<ε):=by
  obtain ⟨u,v,uv,labels⟩:=isolated_coordinate_halfspaces_have_two_distinct_ideal_labels s hs j jp normal hS
    horizontal vertical d hd core rp rr target lim escape finer shrinks A iso blowup regular hits outside m axis flat
  refine ⟨u,v,uv,?_⟩
  intro C closed avoidU avoidV K compact nz ε ep
  let Z:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  apply compact_material_test_of_all_converging_samples finer Z _ compact
  intro x hx q hit
  rcases lt_trichotomy (inner ℝ x m) 0 with neg|eq|pos
  · filter_upwards [((labels x q hit).2 neg).eventually (closed.isOpen_compl.mem_nhds avoidV)] with i miss
    exact fun inC=>(miss inC).elim
  · have xr:x∈L\P:=⟨flat.2.1 eq,fun h=>nz ((iso h) ▸ hx)⟩
    let n:=euclideanUnitChartNormal (A.patches x xr).position 0
    have sign:m=n ∨ m= -n:=A.given_normal_eq_chart_sign xr flat.1 (flat.2.2.2 x xr eq x (A.mem_leaf_self x))
    obtain ⟨η,hη,control⟩:=raw_uniform_nearby_unoriented_normals finer A xr regular hits outside _ unit orth ep
    have vanish:Tendsto (fun i=>|inner ℝ (Z i (q i)) m|) (l:Filter ℕ) (𝓝 0):=by
      rw [←abs_zero,←eq]
      exact ((hit.inner tendsto_const_nhds).abs)
    filter_upwards [vanish.eventually_lt_const ep,hit.eventually (ball_mem_nhds x hη),control] with i height near normals
    intro _
    refine ⟨height,?_⟩
    have bound:=normals (q i) near
    change ‖N (coordinateToEuclidean (s.position (q i)))-n‖<ε ∨ ‖N (coordinateToEuclidean (s.position (q i)))+n‖<ε at bound
    rcases sign with h|h
    · rw [h];exact bound
    · rw [h,sub_neg_eq_add,←sub_eq_add_neg];exact bound.symm
  · filter_upwards [((labels x q hit).1 pos).eventually (closed.isOpen_compl.mem_nhds avoidU)] with i miss
    exact fun inC=>(miss inC).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_coordinate_blowdown_all_other_ideal_angles_flatten_uniformly
