import TwoAxisHelicoid.PaperInfinitelyManyWholeProperSectionLinesForceDivergingCountsOnEveryExactSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology
/-- The actual physical level cuts through a compact observation set, counted without any regular-value assumption. -/
def physicalLevelsWithManyCrossings {X:Type*}(h:X→ℝ)(K:Set X)(m:ℕ):Set ℝ:=
  {t|∃f:Fin m→X,Injective f ∧ ∀i,f i∈K ∧ h (f i)=t}
/-- Coincident sample points are excluded before taking the projected compact sets, by requiring a positive separation. This proves measurable dependence of genuine multiplicity on real height even at tangencies. -/
theorem the_heights_with_a_prescribed_number_of_distinct_points_on_a_compact_physical_observation_set_are_borel
    {X:Type*}[MetricSpace X](h:X→ℝ)(hc:Continuous h)(K:Set X)(ck:IsCompact K)(m:ℕ):
    MeasurableSet (physicalLevelsWithManyCrossings h K m):=by
  cases m with
  | zero =>
    have eq:physicalLevelsWithManyCrossings h K 0=univ:=by
      exact eq_univ_of_forall (fun t=>⟨Fin.elim0,fun i=>i.elim0,fun i=>i.elim0⟩)
    rw [eq];exact MeasurableSet.univ
  | succ m =>
    let :CompactSpace K:=isCompact_iff_compactSpace.mp ck
    let W:=Fin (m+1)→K
    let H(i:Fin (m+1))(p:W):ℝ:=h (p i)
    have hH(i:Fin (m+1)):Continuous (H i):=hc.comp (continuous_subtype_val.comp (continuous_apply i))
    let A:= {p:W|∀i,H i p=H 0 p}
    let B(n:ℕ):Set W:= {p:W|∀i j:Fin (m+1),i≠j→(1:ℝ)/((n:ℝ)+1)≤dist (p i) (p j)}
    have ca:IsClosed A:=by simpa only [A,Set.ofPred_forall] using isClosed_iInter (fun i=>isClosed_eq (hH i) (hH 0))
    have cb(n:ℕ):IsClosed (B n):=by
      simp only [B,Set.ofPred_forall]
      exact isClosed_iInter (fun i=>isClosed_iInter (fun j=>isClosed_iInter (fun _ : i≠j=>
      isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j)))))
    have meas(n:ℕ):MeasurableSet (H 0 '' (A∩B n)):=((ca.inter (cb n)).isCompact.image (hH 0)).isClosed.measurableSet
    suffices eq:physicalLevelsWithManyCrossings h K (m+1)=⋃n:ℕ,H 0 '' (A∩B n) by rw [eq];exact MeasurableSet.iUnion meas
    ext t
    constructor
    · rintro ⟨f,inj,hf⟩
      let p:W:=fun i=>⟨f i,(hf i).1⟩
      have pa:p∈A:=fun i=>(hf i).2.trans (hf 0).2.symm
      have step(i j:Fin (m+1)):∀ᶠn:ℕ in atTop,i≠j → (1:ℝ)/((n:ℝ)+1)≤dist (p i) (p j):=by
        by_cases eq:i=j
        · exact Eventually.of_forall (fun _ ne=>False.elim (ne eq))
        · have dif:p i≠p j:=fun same=>eq (inj (congrArg Subtype.val same))
          have pos:=dist_pos.mpr dif
          filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const pos] with n hn _
          exact hn.le
      obtain ⟨n,sep⟩:=((eventually_all.mpr (fun i=>eventually_all.mpr (step i))):∀ᶠ n:ℕ in atTop,∀i j:Fin (m+1),i≠j→(1:ℝ)/((n:ℝ)+1)≤dist (p i) (p j)).exists
      exact mem_iUnion.mpr ⟨n,p,⟨pa,sep⟩,(hf 0).2⟩
    · intro ht
      obtain ⟨n,p,⟨pa,sep⟩,val⟩:=mem_iUnion.mp ht
      refine ⟨fun i=>(p i:X),?_,fun i=>⟨(p i).property,(pa i).trans val⟩⟩
      intro i j eq
      by_contra ne
      have zero:dist (p i) (p j)=0:=dist_eq_zero.mpr (Subtype.ext eq)
      have le:=sep i j ne
      rw [zero] at le
      exact (not_le_of_gt (by positivity:(0:ℝ)<1/((n:ℝ)+1))) le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_heights_with_a_prescribed_number_of_distinct_points_on_a_compact_physical_observation_set_are_borel
