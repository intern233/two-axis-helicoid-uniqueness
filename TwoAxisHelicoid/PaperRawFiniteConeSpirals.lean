import TwoAxisHelicoid.PaperRawCompleteConeSpirals
import TwoAxisHelicoid.PaperRawLowCentralProjection
import TwoAxisHelicoid.PaperRealizedFiniteConeComponents

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- On each sufficiently low circular cone of the original-axis
isolated blowdown, the full intersection with the positive leaf has
finitely many components, all complete embedded angular spirals.
Every compact annular ray section is finite. -/
theorem raw_original_axis_low_cones_finitely_many_complete_spiral_components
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
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0)
    {C R₀:ℝ}(cp:0<C)(quad:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    : ∃P:E3→L[ℝ]ℂ,(∀v,‖P v‖≤‖v‖) ∧ (∀v,‖v‖≤‖P v‖+|inner ℝ v m|) ∧
      (∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧ (∀z:ℂ,P ((normalReferencePlaneCoordinates flat.1 z):E3)=z) ∧
      ∃θ:ℝ,0<θ ∧ ∀d:ℝ,0<d→d<θ→
        let M:={v:E3|v∈A.leaf m ∧ inner ℝ v m=d*‖P v‖}
        Nonempty M ∧ (range (connectedComponent:M→Set M)).Finite ∧
        (∀x:M,∃(Y:C(ℝ,M))(g:C(ℝ,ℝ)),Y 0=x ∧ g 0=0 ∧ Topology.IsEmbedding Y ∧ range Y=connectedComponent x ∧
          (∀t:ℝ,P (Y t:E3)=Complex.exp (⟨g t,t⟩:ℂ)*P (x:E3)) ∧
          ((Tendsto g atTop atTop ∧ Tendsto g atBot atBot) ∨ (Tendsto g atTop atBot ∧ Tendsto g atBot atTop))) ∧
        ∀r:ℝ,0<r→∀(R:ℝ)(w:ℂ),{v:E3|v∈A.leaf m ∧ inner ℝ v m=d*‖P v‖ ∧
          r≤‖P v‖ ∧ ‖P v‖≤R ∧ P v=(inner ℝ v m) • w}.Finite:=by
  obtain ⟨P,np,split,ker,pcoord,θ,θp,spirals⟩:=raw_original_axis_all_low_cone_points_on_complete_spirals
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad
  obtain ⟨δ,δp,localInj⟩:=raw_normal_original_axis_central_projection_locally_injective
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad
  obtain ⟨_,_,side,_,_,_,_,closed,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  let T:=innerSL ℝ m
  have act(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  have bd(v:E3):‖v‖≤‖P v‖+|T v|:=by rw [act];exact split v
  have pos(v:E3)(vl:v∈A.leaf m):0<T v:=(act v) ▸ (side v vl).1
  have cl(v:E3)(vc:v∈closure (A.leaf m))(h:0<T v):v∈A.leaf m:=closed v vc ((act v) ▸ h)
  refine ⟨P,np,split,ker,pcoord,min θ δ,lt_min θp δp,?_⟩
  intro d dp dt
  obtain ⟨hit,lifts⟩:=spirals d dp (lt_min_iff.mp dt).1
  have leq(v:E3)(vl:v∈A.leaf m)(cone:T v=d*‖P v‖):
      ∃W:Set E3,IsOpen W ∧ v∈W ∧ InjOn (fun z:E3=>(T z)⁻¹ • P z) (W∩A.leaf m):=by
    have pn:0<‖P v‖:=pos_of_mul_pos_right (cone ▸ pos v vl : 0<d*‖P v‖) dp.le
    have low:T v<δ*‖v‖:=cone.trans_lt ((mul_lt_mul_of_pos_right (lt_min_iff.mp dt).2 pn).trans_le
      (mul_le_mul_of_nonneg_left (np v) δp.le))
    simpa only [act] using localInj P split v vl ((act v) ▸ low)
  have parts:=physical_complete_spirals_are_finitely_many_cone_components (A.leaf m) P T bd cl pos dp leq (by
    simpa only [act] using lifts)
  have same:{v:E3|v∈A.leaf m ∧ T v=d*‖P v‖}={v:E3|v∈A.leaf m ∧ inner ℝ v m=d*‖P v‖}:=by
    ext v;change (_ ∧ T v=_) ↔ _ ∧ _; rw [act]
  dsimp only at parts
  rw [same] at parts
  obtain ⟨v,vl,hv⟩:=hit
  refine ⟨⟨v,vl,hv⟩,?_,?_,?_⟩
  · exact parts.1
  · exact parts.2
  · intro r rp R w
    simpa only [act] using cone_finite_radial_fibers_on_annuli (A.leaf m) P T bd cl dp leq rp R w
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_low_cones_finitely_many_complete_spiral_components
