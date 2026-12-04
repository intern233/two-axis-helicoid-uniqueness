import TwoAxisHelicoid.PaperFlexibleEmbeddedCurveCollars

/-! A finite embedded multicurve is the exact zero fiber of a global cut
map. On each whole collar the global cut equals the corresponding radial
coordinate. Its genuine singular character is intersection with the total
homology class. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {J : Type} [Fintype J]
variable {u : J→C(OrientationCircle,Y)} (K : (j : J)→SpinAnnularCollar (u j))

def spinMulticurveCut : C(Y,OrientationCircle) :=
  ContinuousMap.const Y ((1/2:ℝ):OrientationCircle)+∑ i,((K i).cut-ContinuousMap.const Y ((1/2:ℝ):OrientationCircle))

theorem spinMulticurveCut_on_band (sep : Pairwise (fun i j=>Disjoint (K i).closedBand (K j).closedBand))
    {j : J} {y : Y} (hy : y∈(K j).closedBand) : spinMulticurveCut K y=(K j).cut y := by
  classical
  let b : OrientationCircle := ((1/2:ℝ):OrientationCircle)
  change b+(∑ i,((K i).cut-ContinuousMap.const Y b)) y=_
  rw [ContinuousMap.sum_apply,Finset.sum_eq_single j]
  · change b+((K j).cut y-b)=_
    abel
  · intro i _ ij
    change (K i).cut y-b=0
    exact sub_eq_zero.mpr ((K i).cut_eq_base_off_band (fun mem=>Set.disjoint_left.mp (sep ij) mem hy))
  · simp

theorem spinMulticurveCut_off_bands {y : Y} (outside : ∀ j,y∉(K j).closedBand) :
    spinMulticurveCut K y=((1/2:ℝ):OrientationCircle) := by
  let b : OrientationCircle := ((1/2:ℝ):OrientationCircle)
  change b+(∑ i,((K i).cut-ContinuousMap.const Y b)) y=b
  rw [ContinuousMap.sum_apply]
  have vanish (i : J) : ((K i).cut-ContinuousMap.const Y b) y=0 :=
    sub_eq_zero.mpr ((K i).cut_eq_base_off_band (outside i))
  simp only [vanish,Finset.sum_const_zero,add_zero]

theorem spinMulticurveCut_zero_fiber (sep : Pairwise (fun i j=>Disjoint (K i).closedBand (K j).closedBand)) :
    (spinMulticurveCut K) ⁻¹' {0}=⋃ i,range (u i) := by
  ext y
  change spinMulticurveCut K y=0 ↔ _
  constructor
  · intro hz
    by_cases hit : ∃ i,y∈(K i).closedBand
    · obtain ⟨j,m⟩ := hit
      apply mem_iUnion.mpr
      exact ⟨j,(Set.ext_iff.mp (K j).cut_zero_fiber y).mp ((spinMulticurveCut_on_band K sep m).symm.trans hz)⟩
    · exact (spinCollarCut_base_ne_zero ((spinMulticurveCut_off_bands K (fun j m=>hit ⟨j,m⟩)).symm.trans hz)).elim
  · rintro hy
    obtain ⟨j,q,rfl⟩ := mem_iUnion.mp hy
    have core : u j q∈(K j).closedBand := ⟨(q,0),⟨mem_univ _,by norm_num⟩,(K j).center q⟩
    rw [spinMulticurveCut_on_band K sep core]
    exact (Set.ext_iff.mp (K j).cut_zero_fiber _).mpr (mem_range_self _)

variable [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spinMulticurveCut_intersection (gen : spinEmbeddedCirclesGenerate Y) (v : J→SpinEmbeddedCircle Y)
    (L : (i : J)→SpinAnnularCollar (v i).curve.map) (chars : ∀ i,spinCutCharacter (L i).cut=(v i).dual) :
    spinCutCharacter (spinMulticurveCut L)=spinSurfaceIntersection gen (∑ i,(v i).homology) := by
  let b : OrientationCircle := ((1/2:ℝ):OrientationCircle)
  let h := spinCutAddChar gen
  have hb : h (ContinuousMap.const Y b)=0 := spinCutCharacter_const gen b
  change h (ContinuousMap.const Y b+∑ i,((L i).cut-ContinuousMap.const Y b))=_
  rw [map_add,map_sum,hb,zero_add,map_sum]
  refine Finset.sum_congr rfl (fun i _=>?_)
  rw [map_sub,hb,sub_zero,spinSurfaceIntersection_generator_left]
  exact chars i

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMulticurveCut_intersection
