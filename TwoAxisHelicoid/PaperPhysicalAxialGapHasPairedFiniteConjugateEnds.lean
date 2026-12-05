import TwoAxisHelicoid.PaperExactAxialReflectionOfFilledConjugateComponents
import TwoAxisHelicoid.PaperChosenPlaneGenericLinesHaveFiniteEndTilt
import TwoAxisHelicoid.PaperActualOppositeFiniteConjugateEndpointPairs
import TwoAxisHelicoid.PaperFullAxialGapInOneTruePhysicalLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- Paired physically proper regular sections throughout a prescribed
height interval, with a single common center for the conjugate coordinate. -/
def HasPairedAxialConjugateSections {Z:Type*}[TopologicalSpace Z]
    (X ν:Z→E3)(V:Z→ℝ)(m:E3)(v₀:ℝ)(I B:Set ℝ):Prop:=
      ∀c∈I,c∉B →
        ∃p:(fun w:Z=>inner ℝ (X w) m) ⁻¹' {c},X p.val=c • m ∧
          let K:=connectedComponent p
          let v:=fun q:K=>V q.val.val
          let Y:=fun q:K=>X q.val.val
          let n:=fun q:K=>ν q.val.val
          let w:=fun q:K=>(1+‖Y q‖)*‖coordinateToEuclidean (surfaceCartesianEquiv (n q) ⨯₃ surfaceCartesianEquiv m)‖
          IsOpenEmbedding v ∧ Convex ℝ (range v) ∧
          (∃g:ℝ ≃ₜ K,IsClosedEmbedding (Y ∘ g) ∧ IsProperMap (Y ∘ g)) ∧
          ∃e:K ≃ₜ K,Involutive e ∧
            (∀q:K,Y (e q)=trueMaterialAxisHalfTurn m (Y q) ∧ n (e q)= -trueMaterialAxisHalfTurn m (n q) ∧ v (e q)+v q=2*v₀) ∧
            ∀b∈closure (range v),b∉range v →
              2*v₀-b∈closure (range v) ∧ 2*v₀-b∉range v ∧
              ∀R ε δ:ℝ,0<ε→0<δ→∃q:K,|v q-b|<δ ∧ |v (e q)-(2*v₀-b)|<δ ∧ R<‖Y q‖ ∧
                ‖Y (e q)‖=‖Y q‖ ∧ w q<ε ∧ w (e q)<ε

/-- The given polar leaf has, outside one countable exceptional set
throughout its entire axial gap, genuine proper horizontal lines with
a common conjugate center. Every finite missing endpoint has a
reflected partner, with the two ends reached at the same physical
radius and the same arbitrarily small radially weighted tilt. -/
theorem raw_true_axial_gap_has_same_center_and_paired_finite_conjugate_ends
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(xr:t • m∈L\S):
    letI:=(A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∃h:FilledLeafExactConormal (A.leaf (t • m)) S,∃B:Set ℝ,B.Countable ∧ ∃v₀:ℝ,
      (∀p:RemovableLeafPoint (A.leaf (t • m)) S,∀k:ℝ,p.position=k • m→p.position∈A.leaf (t • m)→surfaceCartesianEquiv m ⬝ᵥ h.primitive p=v₀) ∧
      HasPairedAxialConjugateSections RemovableLeafPoint.position h.normal
        (fun p=>surfaceCartesianEquiv m ⬝ᵥ h.primitive p) m v₀ (connectedComponentIn {k:ℝ|k • m∉S} t) B:=by
  let D:=A.leaf (t • m)
  let _:=(A.removableLeafChartCore finer regular xr).toTopologicalSpace
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨_,inv,single,near,_⟩:=raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical
    finer shrinks A blowup regular hits outside nc un orth axis fp conf xr.2
  obtain ⟨h,B,count,lines⟩:=raw_single_leaf_has_proper_slices_and_finite_end_tilt_for_a_chosen_plane s finer shrinks A
    blowup regular hits outside nc un orth fp xr single
  obtain ⟨R,fit⟩:=A.every_filled_primitive_restricts_to_physical_single_leaf finer regular hits xr _ nc un orth single h
  obtain ⟨_,_,_,W,onto,disk⟩:=raw_nonfillable_axial_gap_leaf_has_disk_and_physical_primitive s horizontal vertical
    finer shrinks A blowup regular hits outside hs normal hS no axis fp conf xr.2
  let p₀:RemovableLeafPoint D S:=⟨t • m,Or.inl (A.mem_leaf_self _)⟩
  let v₀:=surfaceCartesianEquiv m ⬝ᵥ h.primitive p₀
  have odd:=(true_axial_disk_has_odd_centered_conjugate_height axis R inv near W onto disk).1
  have dot(z:RawSpatialCoordinates):inner ℝ (coordinateToEuclidean z) m=surfaceCartesianEquiv m ⬝ᵥ z:=by
    rw [real_inner_comm m];exact disk_cartesian_inner _ _
  have center(q:RemovableLeafPoint D S)(k:ℝ)(eq:q.position=k • m)(inside:q.position∈D):surfaceCartesianEquiv m ⬝ᵥ h.primitive q=v₀:=by
    have fixed:trueMaterialAxisHalfTurn m q.position=q.position:=by rw [eq,map_smul,(true_axis_half_turn_acts_on_positions_and_conormal_cross_products axis).1]
    have van:=(odd q.position inside).2
    change inner ℝ (coordinateToEuclidean (R.primitive (trueMaterialAxisHalfTurn m q.position))) m-inner ℝ (coordinateToEuclidean (R.primitive p₀.position)) m=
      -(inner ℝ (coordinateToEuclidean (R.primitive q.position)) m-inner ℝ (coordinateToEuclidean (R.primitive p₀.position)) m) at van
    rw [fixed,(fit q inside).2,(fit p₀ (A.mem_leaf_self _)).2,dot,dot] at van
    change _=surfaceCartesianEquiv m ⬝ᵥ h.primitive p₀
    linarith
  refine ⟨h,B,count,v₀,center,?_⟩
  intro c ci cb
  have cg:c • m∉S:=connectedComponentIn_subset _ _ ci
  have axial:c • m∈D:=raw_full_connected_axis_gap_is_contained_in_one_leaf s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf xr.2 c ci
  let q₀:RemovableLeafPoint D S:=⟨c • m,Or.inl axial⟩
  have ht:inner ℝ q₀.position m=c:=by change inner ℝ (c • m) m=c;rw [real_inner_smul_left,real_inner_self_eq_norm_sq,fp.1];ring
  let p:(fun w:RemovableLeafPoint D S=>inner ℝ w.position m) ⁻¹' {c}:=⟨q₀,ht⟩
  refine ⟨p,rfl,?_⟩
  intro K v Y n w
  have miss(y:E3)(ys:y∈S):inner ℝ y m≠c:=by
    intro hc;exact cg (((conf y ys).1.trans (congrArg (fun v:ℝ=>v • m) hc)) ▸ ys)
  obtain ⟨ve,conv,proper,ends⟩:=lines c cb miss p
  obtain ⟨e,sq,act⟩:=raw_axial_section_reflects_the_given_filled_conjugate_and_normal s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS no axis fp conf xr axial h p rfl
  have moves(q:K):Y (e q)=trueMaterialAxisHalfTurn m (Y q) ∧ n (e q)= -trueMaterialAxisHalfTurn m (n q) ∧ v (e q)+v q=2*v₀:=by
    obtain ⟨loc,norms,coord⟩:=act q
    exact ⟨loc,norms,coord.trans (congrArg (fun z:ℝ=>2*z) (center q₀ c rfl axial))⟩
  refine ⟨ve,conv,proper,e,sq,moves,?_⟩
  intro b bc missing
  exact true_axis_involution_pairs_every_finite_conjugate_endpoint axis e Y n v v₀ moves bc missing (ends b bc missing)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_true_axial_gap_has_same_center_and_paired_finite_conjugate_ends
