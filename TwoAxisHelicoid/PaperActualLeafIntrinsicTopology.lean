import TwoAxisHelicoid.PaperBlowdownLaminationLeaves

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology

/-- A point of the actual leaf. Its intrinsic topology records the chart
at that point even if other portions of the leaf recur spatially. -/
@[ext] structure IntrinsicBlowdownLeaf {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) (x:E3) where
  position : E3
  mem_leaf : position∈A.leaf x

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)

@[instance_reducible] def BlowdownRegularAtlas.intrinsicLeafTopology : TopologicalSpace (IntrinsicBlowdownLeaf A x) where
  IsOpen U := ∀ q∈U,∀ᶠ z:ℂ in 𝓝 0,∃ p∈U,p.position=coordinateToEuclidean
    ((A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)).position z)
  isOpen_univ := by
    intro q _
    let P := A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)
    obtain ⟨r,rp,_,_,onLeaf⟩ := A.leaf_contains_patch_nbhd regular q.mem_leaf P
    filter_upwards [ball_mem_nhds (0:ℂ) rp] with z hz
    exact ⟨⟨_,(onLeaf z hz).1⟩,mem_univ _,rfl⟩
  isOpen_inter := by
    intro U V u v q h
    filter_upwards [u q h.1,v q h.2] with z ⟨p,hp,eq⟩ ⟨b,hb,eb⟩
    have same : p=b := IntrinsicBlowdownLeaf.ext (eq.trans eb.symm)
    exact ⟨p,⟨hp,same ▸ hb⟩,eq⟩
  isOpen_sUnion := by
    intro B openB q h
    obtain ⟨V,vB,qv⟩ := h
    filter_upwards [openB V vB q qv] with z ⟨p,hp,eq⟩
    exact ⟨p,mem_sUnion_of_mem hp vB,eq⟩

theorem BlowdownRegularAtlas.intrinsicLeaf_position_continuous :
    letI := A.intrinsicLeafTopology regular
    Continuous (IntrinsicBlowdownLeaf.position (A:=A) (x:=x)) := by
  let _ := A.intrinsicLeafTopology regular
  apply continuous_def.mpr
  intro U ou q hq
  let P := A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)
  have h0 : (0:ℂ)∈ball 0 (1/4096:ℝ) := mem_ball_self (by norm_num)
  have cu : ContinuousAt (fun w=>coordinateToEuclidean (P.position w)) 0 :=
    coordinateToEuclidean.continuous.continuousAt.comp (P.analytic 0 h0).continuousAt
  have uc : coordinateToEuclidean (P.position 0)∈U := by
    rw [P.center]
    exact hq
  have into := cu.preimage_mem_nhds (ou.mem_nhds uc)
  obtain ⟨r,rp,_,_,onLeaf⟩ := A.leaf_contains_patch_nbhd regular q.mem_leaf P
  filter_upwards [into,ball_mem_nhds (0:ℂ) rp] with z hz zr
  exact ⟨⟨_,(onLeaf z zr).1⟩,hz,rfl⟩

/-- An open parameter subdisk of an actual regular chart whose image
lies on the leaf is open for the intrinsic leaf topology. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_open_patch {y:E3}
    (P:ActualRegularLimitPatch s a l L y) {U:Set ℂ} (ou:IsOpen U)
    (domain:U⊆ball 0 (1/4096:ℝ)) (onLeaf:∀ w∈U,coordinateToEuclidean (P.position w)∈A.leaf x) :
    letI := A.intrinsicLeafTopology regular
    IsOpen {q:IntrinsicBlowdownLeaf A x | q.position∈(fun w=>coordinateToEuclidean (P.position w)) '' U} := by
  intro q hq
  obtain ⟨w,wu,eq⟩ := hq
  let Q := A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)
  have at0 : (0:ℂ)∈ball 0 (1/4096:ℝ) := mem_ball_self (by norm_num)
  have same : P.position w=Q.position 0 := congrArg WithLp.ofLp (eq.trans Q.center.symm)
  obtain ⟨V,W,_,ow,_,w0,vu,_,_,_,images⟩ :=
    P.compatible A.positive Q (domain wu) at0 same (ou.mem_nhds wu) univ_mem
  filter_upwards [ow.mem_nhds w0] with z zw
  obtain ⟨b,bV,eb⟩ := images.symm ▸ (mem_image_of_mem Q.position zw)
  have ee := congrArg coordinateToEuclidean eb
  refine ⟨⟨_,onLeaf b (vu bV)⟩,⟨b,vu bV,rfl⟩,ee⟩

end TwoAxisHelicoid.Paper
