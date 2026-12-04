import TwoAxisHelicoid.PaperMaterialDiskRoutes
import TwoAxisHelicoid.PaperCompactMarkedWeakDisks
import TwoAxisHelicoid.PaperActualWeakMinimalGraphPair
noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Actual finite cover and rooted return paths around an arbitrary compact
test support in a path-connected parameter domain. Compact smooth partition
weights and uniformly small marked weak solutions use these same disks. -/
theorem BlowdownRegularAtlas.actual_compact_material_disk_routes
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
      (∀ z∈Ω,(∀ j, HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      let X:=coordinateToEuclidean ∘ Y
      let V:=euclideanUnitChartNormal Y
      ∀ K:Set ℂ, IsCompact K → K⊆Ω → IsPathConnected Ω → ∀ o∈Ω,
      ∃ J:Finset K, ∃ G:MaterialDiskRoutes J o Ω, ∃ χ:J→ℂ→ℝ, ∃ O:Set ℂ,
        IsOpen O ∧ K⊆O ∧ O⊆Ω ∧
        (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i)⊆G.disk i ∧ ∀ z,0≤χ i z) ∧
        (∀ z∈O, (∑ i,χ i z)=1 ∧ ∀ e:ℂ,(∑ i,fderiv ℝ (χ i) z e)=0) ∧
        ∀ ε>0, ∃ δ:ℝ, 0<δ ∧ ∀ᶠ j in (l:Filter ℕ), ∀ k:J,
          let W:=G.disk k
          ∀ b∈W, ∀ p:s.carrier, ∀ t:ℝ, |t|<δ →
          a j • coordinateToEuclidean (s.position p)=X b+t • V b →
          ∃ u:ℂ→ℝ, ∃ f:ℂ→s.carrier, u b=t ∧ f b=p ∧
            ContDiffOn ℝ ∞ u W ∧ ContinuousOn f W ∧ PhysicalSheetWeakAreaEquation Y u W ∧
            ∀ w∈W, |u w|+‖fderiv ℝ u w‖<ε ∧
              a j • coordinateToEuclidean (s.position (f w))=X w+u w • V w := by
  classical
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom K kc sub pc o ho
  obtain ⟨J,r,rp,covers,cl,windows⟩:=A.compact_marked_original_weak_disks
    hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op sf geom K kc sub
  let join (i:J):JoinedIn Ω o i.val.val:=pc.joinedIn o ho i.val.val (sub i.val.property)
  let G:MaterialDiskRoutes J o Ω:={
    center:=fun i=>i.val.val
    radius:=fun i=>2*r i.val
    positive:=fun i=>mul_pos (by norm_num) (rp i.val)
    closed_inside:=fun i=>cl i.val i.property
    root:=fun i=>(join i).somePath
    root_inside:=fun i t=>(join i).somePath_mem t }
  let O:=⋃ i:J,ball i.val.val (r i.val)
  obtain ⟨χ,smooth,unity⟩:=smooth_material_disk_partition (fun i:J=>i.val.val) (fun i=>r i.val) (fun i=>rp i.val)
  refine ⟨J,G,χ,O,isOpen_iUnion (fun _=>isOpen_ball),?_,?_,smooth,unity,windows⟩
  · intro z hz
    obtain ⟨i,ij,hi⟩:=mem_iUnion₂.mp (covers hz)
    exact mem_iUnion.mpr ⟨⟨i,ij⟩,hi⟩
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    exact cl i.val i.property (ball_subset_closedBall ((ball_subset_ball (show r i.val≤2*r i.val by linarith [rp i.val])) hi))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.actual_compact_material_disk_routes
