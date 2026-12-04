import TwoAxisHelicoid.PaperActualGlobalDoubleDiskGraphs
import TwoAxisHelicoid.PaperTransportedPhysicalSheetCount
import TwoAxisHelicoid.PaperCompactSheetTransversality

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval

/-- One thickness controls every pair of continuously tracked original sheets
along every path in a compact regular leaf parameter window. The number of
intervening physical heights, including both boundary sheets, is finite and
unchanged between the two ends of the path. -/
theorem BlowdownRegularAtlas.compact_sheet_transport_preserves_count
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
          Continuous u → Continuous v → (∀ t,u t<v t ∧ -δ<u t ∧ v t<δ) →
          let Z:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
          (∀ t,X (γ t)+u t • V (γ t)∈range Z) → (∀ t,X (γ t)+v t • V (γ t)∈range Z) →
          let B:=fun t=>{b:ℝ | b∈Icc (u t) (v t) ∧ X (γ t)+b • V (γ t)∈range Z}
          (∀ t,(B t).Finite) ∧ Nat.card (B 0)=Nat.card (B 1) := by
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
  let B:=fun t=>{b:ℝ|b∈Icc (u t) (v t) ∧ X (γ t)+b • V (γ t)∈range (T j)}
  have emb:IsClosedEmbedding (T j):=(Homeomorph.smulOfNeZero (a j) (A.positive j).ne').isClosedEmbedding.comp
    (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have ctr (p:s.carrier):=
    scaled_original_surface_smooth_normal_chart s hN_perp (A.positive j) p
  obtain ⟨_,cover,fib⟩:=physical_normal_strip_finite_cover op X V (T j) N emb sx sv hN_cont ctr
    γ.continuous (fun t=>sub (inK t)) cu cv (fun t=>(sep t).1) low high (by
      intro t b hb p eq
      have bound:|b|<δ:=abs_lt.mpr ⟨(sep t).2.1.trans_le hb.1,hb.2.trans_lt (sep t).2.2⟩
      have angle:=hj _ (inK t) b bound p eq.symm
      exact fun h=>by rw [h,abs_zero] at angle; norm_num at angle)
  have path (t:unitInterval):Path 0 t:=⟨⟨fun s=>s*t,continuous_id.mul continuous_const⟩,zero_mul _,one_mul _⟩
  have count (t:unitInterval):=(transported_strip_height_count B cover fib (path t))
  exact ⟨fun t=>(count t).2.1,(count 1).2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.compact_sheet_transport_preserves_count
