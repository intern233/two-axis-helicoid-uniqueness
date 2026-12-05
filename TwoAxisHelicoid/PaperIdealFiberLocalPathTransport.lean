import TwoAxisHelicoid.PaperIdealAngularNormalMultiplicity
import TwoAxisHelicoid.PaperMaterialPathComponentTransport
import TwoAxisHelicoid.PaperSmoothPhysicalChartNormal


noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval

theorem BlowdownRegularAtlas.angular_normal_fiber_continues_in_short_leaf_parameter
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {u:ℂ} {T:Set ℂ→Set s.carrier} {x:E3} (reg:x∈L \ S) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ Ω:Set ℂ,IsOpen Ω →
      (∀ z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z∈Ω,ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z)) →
      ∀γ:C(unitInterval,ℂ),(∀t,γ t∈Ω) → ∀c:E3,∀r:ℝ,0<r →
      (∀t, dist (coordinateToEuclidean (Y (γ t))) c<r/2) →
      (∀V∈𝓝 u,∃U∈𝓝 u,∀ᶠ i in (l:Filter ℕ),
        let Z:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
        ∀p∈T U,dist (Z p) c<r→connectedComponentIn (Z ⁻¹' ball c (2*r)) p⊆T V) →
      A.HasIdealAngularNormalFiber u T (F (γ 0)).position →
        ∀t,A.HasIdealAngularNormalFiber u T (F (γ t)).position:=by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op smooth geom γ within c r rp near controls many
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let X:=coordinateToEuclidean ∘ Y
  let V:=euclideanUnitChartNormal Y
  let Z:=fun j (p:s.carrier)=>a j • coordinateToEuclidean (s.position p)
  have eq(t:unitInterval): A.HasIdealAngularNormalFiber u T (F (γ t)).position ↔
      ∀W∈𝓝 u,MarkedNormalMultiplicity (l:Filter ℕ) Z (T W) (X (γ t)) (V (γ t)):=by
    let q:=F (γ t)
    have qr:=A.leaf_subset_regular reg q.mem_leaf
    let nv:=euclideanUnitChartNormal (A.patches q.position qr).position 0
    have sign:V (γ t)=nv ∨ V (γ t)= -nv:=A.cover_chart_normal_at_center reg F (γ t) (smooth _ (within t)) (geom _ (within t)).2
    have ix:X (γ t)=q.position:=surfaceEuclidean_toCartesian _
    rw [ix]
    constructor
    · rintro ⟨_,initial⟩ W nw
      exact (marked_normal_multiplicity_sign _ _ _ _ _ _ sign).mpr (initial W nw)
    · intro next
      exact ⟨qr,fun W nw=>(marked_normal_multiplicity_sign _ _ _ _ _ _ sign).mp (next W nw)⟩
  have lift:=A.original_sheets_continue_along_any_path hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op smooth geom γ within
  obtain ⟨d,dp,order⟩:=A.compact_sheet_transport_order_and_uniqueness hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op smooth geom
    (range γ) (isCompact_range γ.continuous) (by rintro z ⟨t,rfl⟩;exact within t)
  have physical(i:ℕ):IsEmbedding (Z i):=(Homeomorph.smulOfNeZero (a i) (A.positive i).ne').isEmbedding.comp
    (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding)
  have xc:Continuous (X ∘ γ):=continuous_iff_continuousAt.mpr fun t=>
    (coordinateToEuclidean.continuous.continuousAt.comp ((geom _ (within t)).1.continuousAt)).comp γ.continuous.continuousAt
  have vc:Continuous (V ∘ γ):=continuous_iff_continuousAt.mpr fun t=>
    (smooth_actual_chart_unit_normal (geom _ (within t)).1 (geom _ (within t)).2).continuousAt.comp γ.continuous.continuousAt
  intro t
  apply (eq t).mpr
  intro W nw
  obtain ⟨U,nu,mark⟩:=controls W nw
  apply marked_normal_heights_survive_short_path physical (X ∘ γ) (V ∘ γ) xc vc
    (fun t=>euclideanUnitChartNormal_unit (geom _ (within t)).2) rp near (T U) (T W) mark lift _ ((eq 0).mp many U nu) t
  refine ⟨d,dp,?_⟩
  filter_upwards [order] with i hi
  intro f g bounds hf hg lt
  exact (hi γ (fun t=>mem_range_self t) f g f.continuous g.continuous bounds hf hg).2 lt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.angular_normal_fiber_continues_in_short_leaf_parameter
