import TwoAxisHelicoid.PaperTheCompatibleNormalizedDisksOfOneGenuineTranslatedOriginalSequenceDefineConnectedRegularSecondaryLeavesContainingEveryConnectedActualPlaque
import TwoAxisHelicoid.PaperBlowdownLaminationLeaves
import TwoAxisHelicoid.PaperActualLeafIntrinsicTopology
import TwoAxisHelicoid.PaperActualLeafOpenCharts
import TwoAxisHelicoid.PaperActualLeafChartedSpace
import TwoAxisHelicoid.ImmersionAtlas
import TwoAxisHelicoid.MaximalHarmonicImmersionChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology

/-- A point of the actual leaf. Its intrinsic topology records the chart
at that point even if other portions of the leaf recur spatially. -/
@[ext] structure IntrinsicSecondaryLeaf {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) (x:E3) where
  position : E3
  mem_leaf : position∈A.leaf x

variable {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (regular:x∈L\S)

@[instance_reducible] def SecondaryBlowdownAtlas.intrinsicLeafTopology : TopologicalSpace (IntrinsicSecondaryLeaf A x) where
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
    have same : p=b := IntrinsicSecondaryLeaf.ext (eq.trans eb.symm)
    exact ⟨p,⟨hp,same ▸ hb⟩,eq⟩
  isOpen_sUnion := by
    intro B openB q h
    obtain ⟨V,vB,qv⟩ := h
    filter_upwards [openB V vB q qv] with z ⟨p,hp,eq⟩
    exact ⟨p,mem_sUnion_of_mem hp vB,eq⟩

theorem SecondaryBlowdownAtlas.intrinsicLeaf_position_continuous :
    letI := A.intrinsicLeafTopology regular
    Continuous (IntrinsicSecondaryLeaf.position (A:=A) (x:=x)) := by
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
theorem SecondaryBlowdownAtlas.intrinsicLeaf_open_patch {y:E3}
    (P:SecondaryRegularPatch s centers a l L y) {U:Set ℂ} (ou:IsOpen U)
    (domain:U⊆ball 0 (1/4096:ℝ)) (onLeaf:∀ w∈U,coordinateToEuclidean (P.position w)∈A.leaf x) :
    letI := A.intrinsicLeafTopology regular
    IsOpen {q:IntrinsicSecondaryLeaf A x | q.position∈(fun w=>coordinateToEuclidean (P.position w)) '' U} := by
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
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology

variable {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (regular:x∈L\S)

def SecondaryBlowdownAtlas.intrinsicPatchMap {y:E3}
    (P:SecondaryRegularPatch s centers a l L y) (U:Set ℂ)
    (onLeaf:∀ w∈U,coordinateToEuclidean (P.position w)∈A.leaf x) :
    U→IntrinsicSecondaryLeaf A x := fun w=>⟨_,onLeaf w w.property⟩

theorem SecondaryBlowdownAtlas.intrinsicLeaf_patch_continuous {y:E3}
    (P:SecondaryRegularPatch s centers a l L y) {U:Set ℂ} (ou:IsOpen U)
    (domain:U⊆ball 0 (1/4096:ℝ))
    (onLeaf:∀ w∈U,coordinateToEuclidean (P.position w)∈A.leaf x) :
    letI := A.intrinsicLeafTopology regular
    Continuous (A.intrinsicPatchMap P U onLeaf) := by
  let _ := A.intrinsicLeafTopology regular
  let f := A.intrinsicPatchMap P U onLeaf
  apply continuous_def.mpr
  intro O oo
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  let q := f w
  let Q := A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)
  have good : ∀ᶠ v:ℂ in 𝓝 0,∃ p∈O,p.position=coordinateToEuclidean (Q.position v) := oo q hw
  obtain ⟨δ,dp,bd⟩ := Metric.mem_nhds_iff.mp good
  have ze : (0:ℂ)∈ball 0 (1/4096:ℝ) := mem_ball_self (by norm_num)
  have eq : P.position w=Q.position 0 := congrArg WithLp.ofLp Q.center.symm
  obtain ⟨V,W,ov,_,wv,_,_,wd,_,_,im⟩ := P.compatible A.positive Q (domain w.property) ze eq
    (ou.mem_nhds w.property) (ball_mem_nhds (0:ℂ) dp)
  apply Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds (ov.mem_nhds wv))
  intro u hu
  have has : P.position u∈Q.position '' W := im ▸ mem_image_of_mem P.position hu
  obtain ⟨b,bw,eb⟩ := has
  obtain ⟨p,po,coincides⟩ := bd (wd bw)
  have peq : p=f u := IntrinsicSecondaryLeaf.ext (coincides.trans (congrArg coordinateToEuclidean eb))
  change f u∈O
  rw [← peq]
  exact po

/-- The actual conformal parameter of a regular blowdown patch is an
open embedding into the leaf under the intrinsic topology. -/
theorem SecondaryBlowdownAtlas.intrinsicLeaf_openEmbedding_patch {y:E3}
    (P:SecondaryRegularPatch s centers a l L y) {U:Set ℂ} (ou:IsOpen U)
    (domain:U⊆ball 0 (1/4096:ℝ)) (one:InjOn P.position U)
    (onLeaf:∀ w∈U,coordinateToEuclidean (P.position w)∈A.leaf x) :
    letI := A.intrinsicLeafTopology regular
    IsOpenEmbedding (A.intrinsicPatchMap P U onLeaf) := by
  let _ := A.intrinsicLeafTopology regular
  let f := A.intrinsicPatchMap P U onLeaf
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨A.intrinsicLeaf_patch_continuous regular P ou domain onLeaf,?_,?_⟩
  · intro w b same
    exact Subtype.ext (one w.property b.property
      (congrArg (fun q:IntrinsicSecondaryLeaf A x=>WithLp.ofLp q.position) same))
  · intro V ov
    let T := Subtype.val '' V
    have ot : IsOpen T := ou.isOpenMap_subtype_val V ov
    have sub : T⊆U := by rintro _ ⟨v,_,rfl⟩;exact v.property
    have eq : f '' V = {q:IntrinsicSecondaryLeaf A x | q.position∈(fun u=>coordinateToEuclidean (P.position u)) '' T} := by
      ext q
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨v,⟨v,hv,rfl⟩,rfl⟩
      · rintro ⟨w,⟨v,hv,rfl⟩,same⟩
        exact ⟨v,hv,IntrinsicSecondaryLeaf.ext same⟩
    rw [eq]
    exact A.intrinsicLeaf_open_patch regular P ot (sub.trans domain) (fun w hw=>onLeaf w (sub hw))

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology

variable {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (regular:x∈L\S)

theorem SecondaryBlowdownAtlas.intrinsicLeaf_hausdorff :
    letI := A.intrinsicLeafTopology regular
    T2Space (IntrinsicSecondaryLeaf A x) := by
  let _ := A.intrinsicLeafTopology regular
  exact T2Space.of_injective_continuous (fun _ _ h=>IntrinsicSecondaryLeaf.ext h)
    (A.intrinsicLeaf_position_continuous regular)

/-- On a genuine leaf chart the spatial map in the new coordinates is
the original regular harmonic conformal parameter, centered at zero. -/
theorem SecondaryBlowdownAtlas.intrinsicLeaf_chart_at (q:IntrinsicSecondaryLeaf A x) :
    letI := A.intrinsicLeafTopology regular
    ∃ e:OpenPartialHomeomorph (IntrinsicSecondaryLeaf A x) ℂ,∃ r:ℝ,0<r ∧
      r≤1/4096 ∧ q∈e.source ∧ e q=0 ∧ e.target=ball 0 r ∧
      ∀ w∈ball (0:ℂ) r,(e.symm w).position=coordinateToEuclidean
        ((A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)).position w) := by
  let _ := A.intrinsicLeafTopology regular
  let P := A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)
  obtain ⟨r,rp,rs,one,onLeaf⟩ := A.leaf_contains_patch_nbhd regular q.mem_leaf P
  let U := ball (0:ℂ) r
  let z₀ : U := ⟨0,mem_ball_self rp⟩
  let _ : Nonempty U := ⟨z₀⟩
  let f := A.intrinsicPatchMap P U (fun w hw=>(onLeaf w hw).1)
  have emb : IsOpenEmbedding f := A.intrinsicLeaf_openEmbedding_patch regular P
    isOpen_ball (ball_subset_ball rs) one _
  let E := emb.toOpenPartialHomeomorph f
  let D := isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:U→ℂ)
  have eq : f z₀=q := IntrinsicSecondaryLeaf.ext P.center
  refine ⟨E.symm.trans D,r,rp,rs,?_,?_,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_,?_⟩
    · change q∈E.target
      rw [← eq]
      exact E.map_source (Set.mem_univ z₀)
    · exact Set.mem_univ _
  · change (E.symm q:ℂ)=0
    rw [← eq,emb.toOpenPartialHomeomorph_left_inv]
  · ext w
    change w∈D.target ∧ D.symm w∈E.source ↔ w∈U
    simp [D,E]
  · intro w hw
    change (f (D.symm w)).position=_
    have back : (D.symm w:ℂ)=w := isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv
      (Subtype.val:U→ℂ) ⟨⟨w,hw⟩,rfl⟩
    change coordinateToEuclidean (P.position (D.symm w))=_
    rw [back]

/-- The atlas consists of the preferred genuine regular parameter at each
point, expressed in the intrinsic topology of the actual blowdown leaf. -/
@[instance_reducible] def SecondaryBlowdownAtlas.intrinsicLeafChartedSpace :
    letI := A.intrinsicLeafTopology regular
    ChartedSpace ℂ (IntrinsicSecondaryLeaf A x) := by
  let _ := A.intrinsicLeafTopology regular
  let e := fun q=>Classical.choose (A.intrinsicLeaf_chart_at regular q)
  refine ⟨range e,e,?_,fun q=>mem_range_self q⟩
  intro q
  obtain ⟨r,_,_,hq,_,_,_⟩ := Classical.choose_spec (A.intrinsicLeaf_chart_at regular q)
  exact hq

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold

variable {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (regular:x∈L\S)

def IntrinsicSecondaryLeaf.cartesian (q:IntrinsicSecondaryLeaf A x) : Fin 3→ℝ :=
  WithLp.ofLp q.position

/-- Every preferred leaf chart is a regular harmonic conformal chart
for the actual ambient coordinate map. -/
theorem SecondaryBlowdownAtlas.intrinsicLeaf_chart_geometry :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    ∀ e∈atlas ℂ (IntrinsicSecondaryLeaf A x),
      RegularImmersionChart (IntrinsicSecondaryLeaf.cartesian A) e ∧
      HarmonicImmersionChart (IntrinsicSecondaryLeaf.cartesian A) e := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  intro e he
  obtain ⟨q,rfl⟩ := he
  let P := A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)
  let c := Classical.choose (A.intrinsicLeaf_chart_at regular q)
  obtain ⟨r,_,rs,_,_,target,formula⟩ := Classical.choose_spec (A.intrinsicLeaf_chart_at regular q)
  let F := IntrinsicSecondaryLeaf.cartesian A (x:=x)
  have data (z:ℂ) (hz:z∈c.target) :
      z∈ball (0:ℂ) (1/4096:ℝ) ∧ (F ∘ c.symm)=ᶠ[𝓝 z] P.position := by
    have on : z∈ball (0:ℂ) r := target ▸ hz
    refine ⟨ball_subset_ball rs on,?_⟩
    filter_upwards [isOpen_ball.mem_nhds on] with w hw
    exact congrArg WithLp.ofLp (formula w hw)
  change RegularImmersionChart F c ∧ HarmonicImmersionChart F c
  constructor
  · intro z hz
    obtain ⟨inDom,germ⟩ := data z hz
    exact ⟨(P.analytic z inDom).contDiffAt.congr_of_eventuallyEq germ,germ.fderiv_eq (𝕜:=ℝ) ▸ P.regular z inDom⟩
  · intro z hz
    obtain ⟨inDom,germ⟩ := data z hz
    have hd := (P.analytic z inDom).differentiableAt
    refine ⟨?_,?_,?_⟩
    · intro j
      exact (harmonicAt_congr_nhds (germ.fun_comp (fun v:Fin 3→ℝ=>v j))).mpr
        ((P.harmonic z inDom).comp_CLM (ContinuousLinearMap.proj j))
    · apply (conformalCoordinateDerivatives_iff_dot (hd.congr_of_eventuallyEq germ)).mpr
      rw [germ.fderiv_eq (𝕜:=ℝ)]
      exact (conformalCoordinateDerivatives_iff_dot hd).mp (P.conformal z inDom)
    · rw [germ.fderiv_eq (𝕜:=ℝ)]
      exact P.regular z inDom

theorem SecondaryBlowdownAtlas.intrinsicLeaf_isManifold :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    IsManifold 𝓘(ℝ,ℂ) ∞ (IntrinsicSecondaryLeaf A x) := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  apply isManifold_of_contDiffOn
  intro e f he hf z hz
  exact (regularImmersionChart_transition (A.intrinsicLeaf_chart_geometry regular e he).1
    (A.intrinsicLeaf_chart_geometry regular f hf).1 hz.1).contDiffWithinAt

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology

variable {s:PaperSurface} {centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (regular:x∈L\S)

/-- Connectivity in the leaf's own topology follows by lifting each
direct plaque step, even if the leaf recurs in the ambient space. -/
theorem SecondaryBlowdownAtlas.intrinsicLeaf_pathConnected :
    letI := A.intrinsicLeafTopology regular
    PathConnectedSpace (IntrinsicSecondaryLeaf A x) := by
  let _ := A.intrinsicLeafTopology regular
  have steps {u v:E3} (h:A.leafRel u v) :
      ∀ (hu:u∈A.leaf x) (hv:v∈A.leaf x),
      Joined (⟨u,hu⟩:IntrinsicSecondaryLeaf A x) ⟨v,hv⟩ := by
    induction h with
    | rel u v step =>
      intro hu hv
      obtain ⟨ur,_,r,rp,rs,regularDisk,w,hw,atw⟩ := step
      let P := A.patches u ur
      have onDisk (t:ℂ) (ht:t∈ball 0 r) : coordinateToEuclidean (P.position t)∈A.leaf x :=
        Relation.EqvGen.trans x u _ hu (Relation.EqvGen.rel _ _
          ⟨ur,regularDisk t ht,r,rp,rs,regularDisk,t,ht,rfl⟩)
      let E := A.intrinsicPatchMap P (ball 0 r) onDisk
      let z₀ : ball (0:ℂ) r := ⟨0,mem_ball_self rp⟩
      let z₁ : ball (0:ℂ) r := ⟨w,hw⟩
      have cu : Continuous E := A.intrinsicLeaf_patch_continuous regular P isOpen_ball
        (ball_subset_ball rs) onDisk
      let _ := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_ball (x:=(0:ℂ)) rp)
      have joined := (PathConnectedSpace.joined z₀ z₁).map cu
      have start : E z₀=(⟨u,hu⟩:IntrinsicSecondaryLeaf A x) := IntrinsicSecondaryLeaf.ext P.center
      have finish : E z₁=(⟨v,hv⟩:IntrinsicSecondaryLeaf A x) := IntrinsicSecondaryLeaf.ext atw
      rwa [start,finish] at joined
    | refl u => exact fun hu _=>Joined.refl (⟨u,hu⟩:IntrinsicSecondaryLeaf A x)
    | symm u v _ ih => exact fun hv hu=>(ih hu hv).symm
    | trans u v w huv _ left right =>
      intro hu hw
      have hv := Relation.EqvGen.trans x u v hu huv
      exact (left hu hv).trans (right hv hw)
  refine ⟨⟨⟨x,A.mem_leaf_self x⟩⟩,?_⟩
  intro p q
  exact steps (Relation.EqvGen.trans p.position x q.position
    (Relation.EqvGen.symm _ _ p.mem_leaf) q.mem_leaf) p.mem_leaf q.mem_leaf

end TwoAxisHelicoid.Paper
end

#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.intrinsicLeaf_isManifold
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.intrinsicLeaf_pathConnected
