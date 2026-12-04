import TwoAxisHelicoid.PaperActualGlobalDoubleDiskGraphs
import TwoAxisHelicoid.PaperPhysicalOrderedPathLifts
import TwoAxisHelicoid.PaperCompactSheetTransversality

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval

/-- Small material lifts of any one compact path are unique from their
starting height and preserve the strict ordering of every pair. -/
theorem BlowdownRegularAtlas.compact_sheet_transport_order_and_uniqueness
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
    {x:E3} (reg:x∈L \ S) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ Ω:Set ℂ,IsOpen Ω →
      (∀ z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z∈Ω,ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z)) →
      let X:=coordinateToEuclidean ∘ Y
      let V:=euclideanUnitChartNormal Y
      ∀ K:Set ℂ,IsCompact K → K⊆Ω → ∃ δ:ℝ,0<δ ∧ ∀ᶠ j in (l:Filter ℕ),
        ∀ γ:C(unitInterval,ℂ), (∀ t,γ t∈K) → ∀ u v:unitInterval→ℝ,
          Continuous u → Continuous v → (∀ t,|u t|<δ ∧ |v t|<δ) →
          let Z:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
          (∀ t,X (γ t)+u t • V (γ t)∈range Z) → (∀ t,X (γ t)+v t • V (γ t)∈range Z) →
          (u 0=v 0 → u=v) ∧ (u 0<v 0 → ∀ t,u t<v t) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom K compact sub
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let X:=coordinateToEuclidean ∘ Y
  let V:=euclideanUnitChartNormal Y
  let T:=fun (i:ℕ) (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  have rx (z:ℂ) (hz:z∈Ω):Injective (fderiv ℝ Y z):=(geom z hz).2
  have sx:ContDiffOn ℝ ∞ X Ω:=fun z hz=>(coordinateToEuclidean.contDiff.contDiffAt.comp z (geom z hz).1).contDiffWithinAt
  have sv:ContDiffOn ℝ ∞ V Ω:=fun z hz=>(smooth_actual_chart_unit_normal (geom z hz).1 (rx z hz)).contDiffWithinAt
  have unit (z:ℂ) (hz:z∈Ω):‖V z‖=1:=euclideanUnitChartNormal_unit (rx z hz)
  have phys (z:ℂ):X z=(F z).position:=surfaceEuclidean_toCartesian _
  have yreg (z:ℂ):(F z).position∈L \ S:=A.leaf_subset_regular reg (F z).mem_leaf
  let nv:=fun z:ℂ=>euclideanUnitChartNormal (A.patches (F z).position (yreg z)).position 0
  have sign (z:ℂ) (hz:z∈Ω):V z=nv z ∨ V z= -nv z:=A.cover_chart_normal_at_center reg F z (sf z hz) (rx z hz)
  have point (z:ℂ) (hz:z∈K) := A.transversality_near_normal_parameter hN_unit hN_perp hfiner regular hits outside
    (yreg z) X V (phys z) (sx.continuousOn.continuousAt (op.mem_nhds (sub hz)))
    (sv.continuousOn.continuousAt (op.mem_nhds (sub hz)))
    (Filter.eventually_of_mem (op.mem_nhds (sub hz)) (fun w hw=>unit w hw)) (sign z (sub hz))
  let P := fun (i:ℕ) (z:ℂ) (t:ℝ)=>∀ p:s.carrier, T i p=X z+t • V z → (1:ℝ)/2≤|⟪V z,N p⟫|
  have near (z:ℂ) (hz:z∈K):∃ W∈𝓝 z,∃ d:ℝ,0<d ∧ ∀ᶠ i in (l:Filter ℕ),∀ y∈W,∀ t:ℝ,|t|<d → P i y t := by
    obtain ⟨W,wn,d,dp,ev⟩:=point z hz
    exact ⟨W,wn,d,dp,ev.mono fun i hi y hy t ht p eq=>hi y hy p t ht eq⟩
  obtain ⟨δ,dp,ev⟩:=uniform_compact_sheet_threshold compact P near
  refine ⟨δ,dp,?_⟩
  filter_upwards [ev] with j hj
  intro γ inK u v cu cv sep low high
  have emb:IsClosedEmbedding (T j):=(Homeomorph.smulOfNeZero (a j) (A.positive j).ne').isClosedEmbedding.comp
    (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have ctr (p:s.carrier):=
    scaled_original_surface_smooth_normal_chart s hN_perp (A.positive j) p
  have lift {g:unitInterval→ℝ} (thin:∀ t,|g t|<δ)
      (hits:∀ t,X (γ t)+g t • V (γ t)∈range (T j)) :
      ∀ t,∃ p:s.carrier, X (γ t)+g t • V (γ t)=T j p ∧ ⟪V (γ t),N p⟫≠0 := by
    intro t
    obtain ⟨p,eq⟩:=hits t
    have ang:=hj _ (inK t) (g t) (thin t) p eq
    exact ⟨p,eq.symm,fun z=>by rw [z,abs_zero] at ang; norm_num at ang⟩
  exact physical_normal_tracks_agree_or_keep_order op X V (T j) N emb sx sv hN_cont ctr
    γ.continuous (fun t=>sub (inK t)) cu cv (lift (fun t=>(sep t).1) low) (lift (fun t=>(sep t).2) high) 0
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.compact_sheet_transport_order_and_uniqueness
