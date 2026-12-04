import TwoAxisHelicoid.PaperMaterialDiskRoutes
import TwoAxisHelicoid.PaperActualCompactDiskRoutes
import TwoAxisHelicoid.PaperSimultaneousMaterialCharts
import TwoAxisHelicoid.PaperDoubleLeafAllRankEdges
import TwoAxisHelicoid.PaperActualWeakMinimalGraphPair
noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- On every compact test support in a multiply connected regular leaf
parameter the actual original double sheets realize arbitrarily large finite
word diagrams of smooth weak minimal graphs. All charts and all overlaps
in that diagram are realized simultaneously on the same original surface. -/
theorem BlowdownRegularAtlas.double_leaf_actual_weak_word_charts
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
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ Ω:Set ℂ,IsOpen Ω →
      (∀ z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z∈Ω,(∀ j, HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      let X:=coordinateToEuclidean ∘ Y
      let V:=euclideanUnitChartNormal Y
      ∀ K:Set ℂ, IsCompact K → K⊆Ω → IsPathConnected Ω → ∀ o∈Ω,
      ∃ J:Finset K, ∃ G:MaterialDiskRoutes J o Ω, ∃ χ:J→ℂ→ℝ, ∃ O:Set ℂ,
        IsOpen O ∧ K⊆O ∧ O⊆Ω ∧
        (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i)⊆G.disk i ∧ ∀ z,0≤χ i z) ∧
        (∀ z∈O, (∑ i,χ i z)=1 ∧ ∀ e:ℂ,(∑ i,fderiv ℝ (χ i) z e)=0) ∧
        ∀ ε>0, ∀ n:ℕ, ∀ᶠ j in (l:Filter ℕ),
          let Z:=fun q:s.carrier=>a j • coordinateToEuclidean (s.position q)
          let H:=fun z=>{t:ℝ|X z+t • V z∈range Z}
          ∃ D:G.Edge→ℤ,Nonempty (MaterialWordCharts G n D H (fun i u=>
            ContDiffOn ℝ ∞ u (G.disk i) ∧ PhysicalSheetWeakAreaEquation Y u (G.disk i) ∧
            ∀ z∈G.disk i, |u z|+‖fderiv ℝ u z‖<ε)) := by
  classical
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom K kc sub pc o ho
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let X:=coordinateToEuclidean ∘ Y
  let V:=euclideanUnitChartNormal Y
  let Z:=fun (j:ℕ) (q:s.carrier)=>a j • coordinateToEuclidean (s.position q)
  let H:=fun j z=>{t:ℝ|X z+t • V z∈range (Z j)}
  have smooth (w:ℂ) (hw:w∈Ω):AnalyticAt ℝ Y w:=
    analyticAt_pi_iff.mpr fun k=>_root_.HarmonicAt.analyticAt ((geom w hw).1 k)
  have regY : ∀ w∈Ω, ContDiffAt ℝ ∞ Y w ∧ Injective (fderiv ℝ Y w) :=fun w (hw:w∈Ω)=>And.intro (smooth w hw).contDiffAt (geom w hw).2.2
  obtain ⟨J,G,χ,O,oo,ko,oΩ,weights,unity,windows⟩:=A.actual_compact_material_disk_routes
    hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op sf geom K kc sub pc o ho
  refine ⟨J,G,χ,O,oo,ko,oΩ,weights,unity,?_⟩
  intro ε ep n
  let P:=fun (_:ℕ) (i:J) (u:ℂ→ℝ)=>ContDiffOn ℝ ∞ u (G.disk i) ∧
    PhysicalSheetWeakAreaEquation Y u (G.disk i) ∧ ∀ z∈G.disk i,|u z|+‖fderiv ℝ u z‖<ε
  apply eventually_material_word_charts G n H P
  · exact A.compact_sheet_transport_order_and_uniqueness hN_cont hN_unit hN_perp
      hfiner regular hits outside reg F Ω op sf regY G.compactRegion G.compact_region (G.region_inside ho)
  · intro η hp
    apply uniform_rooted_original_chart_sheets G H P hp
    · obtain ⟨d,dp,extend⟩:=windows (min ε η) (lt_min ep hp)
      refine ⟨d,dp,?_⟩
      filter_upwards [extend] with j charts
      intro i b hb bs
      obtain ⟨q,hq⟩:=hb
      obtain ⟨u,f,ub,_,su,_,weak,data⟩:=charts i (G.center i) (mem_ball_self (G.positive i)) q b bs hq
      refine ⟨u,ub,su.continuousOn,⟨su,weak,fun z hz=>(data z hz).1.trans_le (min_le_left _ _)⟩,?_⟩
      intro z hz
      refine ⟨⟨f z,(data z hz).2⟩,?_⟩
      exact (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ u z))).trans_lt
        ((data z hz).1.trans_le (min_le_right _ _))
    · intro i t tp
      obtain ⟨d,dp,travel⟩:=A.original_sheets_continue_along_any_path hN_cont hN_unit hN_perp
        hfiner regular hits outside reg F Ω op sf regY (G.root i).toContinuousMap (G.root_inside i) t tp
      refine ⟨d,dp,?_⟩
      filter_upwards [travel] with j raw
      intro b hb bs
      obtain ⟨g,g0,all⟩:=raw b bs (by change b∈H j ((G.root i) 0); rwa [(G.root i).source])
      exact ⟨g,g0,fun t=>⟨(all t).2,(all t).1⟩⟩
  · intro η hp
    have rows:=A.double_leaf_supplies_all_word_edges hN_cont hN_unit hN_perp
      hfiner regular hits outside reg p double F Ω op sf regY o ho (fun e:G.Edge=>(G.loop e).toContinuousMap)
      (fun e=>(G.loop e).source) (fun e=>(G.loop e).target)
      (fun e t=>G.region_inside ho (G.loop_mem e t)) n η hp
    filter_upwards [rows] with j result
    obtain ⟨D,A,B,_,sa,sb,seeds,edges⟩:=result
    refine ⟨D,A,B,sa,sb,seeds,?_⟩
    intro s hs e
    obtain ⟨f,g,f0,g0,f1,g1,hitF,hitG,small⟩:=edges s hs e
    exact ⟨f,g,f0,g0,f1,g1,fun t=>⟨hitF t,(small t).2.1,hitG t,(small t).2.2⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.double_leaf_actual_weak_word_charts
