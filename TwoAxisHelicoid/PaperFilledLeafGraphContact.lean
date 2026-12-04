import TwoAxisHelicoid.PaperCenteredGraphSideFunction

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- All contacts of one filled intrinsic leaf with a genuine singular
plaque near its center come from one compact part of that very leaf. -/
theorem BlowdownRegularAtlas.singular_plaque_contact_intrinsically_compact
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (reg:x∈L \ S) {o:E3} (so:o∈S) {r:ℝ} (rp:0<r) (P:RawSingularCenteredGraph A o r) :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    ∃ K:Set (RemovableLeafPoint (A.leaf x) S),IsCompact K ∧
      ∀ᶠ y in 𝓝 o,∀ q:RemovableLeafPoint (A.leaf x) S,
        q.position=y → P.heightGap y=0 → q∈K := by
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let Z:=P.patch (le_refl r)
  have eq0:coordinateToEuclidean (Z.toFun 0)=o:=congrArg coordinateToEuclidean P.position_zero
  have cv:Tendsto P.basePoint (𝓝 o) (𝓝 0):=P.basePoint_center ▸ P.basePoint_continuous.continuousAt.tendsto
  by_cases atCenter:∃ q:RemovableLeafPoint (A.leaf x) S,q.position=o
  · obtain ⟨q0,at0⟩:=atCenter
    obtain ⟨K,kc,germ⟩:=A.filled_leaf_captures_minimal_disk_germ finer regular reg q0 Z isOpen_ball
      (mem_ball_self rp) (eq0.trans at0.symm)
    refine ⟨K,kc,?_⟩
    filter_upwards [cv.eventually germ] with y cover
    intro q position zero
    obtain ⟨p,hp,meet⟩:=cover
    have eq:p=q:=RemovableLeafPoint.ext (meet.trans ((P.position_of_zero_gap zero).trans position.symm))
    exact eq ▸ hp
  · refine ⟨∅,isCompact_empty,?_⟩
    filter_upwards [cv.eventually (ball_mem_nhds (0:ℂ) rp)] with y near
    intro q pos zero
    exfalso
    apply atCenter
    have matchP:=P.position_of_zero_gap zero
    by_cases center:P.basePoint y=0
    · rw [center] at matchP
      exact ⟨q,pos.trans (matchP.symm.trans eq0)⟩
    have shared:y∈A.leaf P.leafPoint:=matchP ▸ (Z.punctured _ near center)
    have out:y∉S:=(A.leaf_subset_regular P.leaf_regular shared).2
    have sharedX:y∈A.leaf x:=pos ▸ (q.lies.resolve_right (fun h=>out (pos ▸ h.1)))
    have eqleaf:A.leaf x=A.leaf P.leafPoint:=(A.leaf_eq_or_disjoint x P.leafPoint).resolve_right
      (fun dis=>Set.disjoint_left.mp dis sharedX shared)
    have disk:HasPuncturedMinimalDiskAt (A.leaf x) o:=eqleaf ▸ P.removable_disk rp
    exact ⟨⟨o,Or.inr ⟨so,disk⟩⟩,rfl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.singular_plaque_contact_intrinsically_compact
