import TwoAxisHelicoid.PaperActualRawEndAllLevelComponents
import TwoAxisHelicoid.PaperBBHeightProperness
import TwoAxisHelicoid.PaperRawAllHeightLevels
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bornology
open scoped Topology ContDiff Manifold

/-- The two ends of one actual proper real line provide both escaping
horizontal arms in the Bernstein–Breiner height criterion. -/
theorem real_proper_height_trace_gives_BB_arms {M:Type*} [TopologicalSpace M]
    (W:M→ℂ) (c:ℝ) (γ:ℝ→M) (proper:IsProperMap γ) (inj:Injective γ)
    (hc:∀ t,(W (γ t)).re=c) : Nonempty (BBHorizontalLevelArms M W c) := by
  let pos := fun t:ℝ => γ (t+1)
  let neg := fun t:ℝ => γ (-t-1)
  refine ⟨⟨pos,neg,(proper.continuous.comp (continuous_id.add continuous_const)).continuousOn,
    (proper.continuous.comp (continuous_id.neg.sub continuous_const)).continuousOn,
    fun t _=>hc _,fun t _=>hc _,?_,?_,?_⟩⟩
  · apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ ⟨w,hw,eq⟩
    have impossible : -w-1=t+1 := inj eq
    change 0≤t at ht
    change 0≤w at hw
    linarith
  · intro K ck
    obtain ⟨R,bnd⟩ := isBounded_iff_forall_norm_le.mp (proper.isCompact_preimage ck).isBounded
    refine ⟨|R|+1,by change 0≤|R|+1; positivity,fun hit => ?_⟩
    have far := bnd (|R|+1+1) hit
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)] at far
    linarith [le_abs_self R]
  · intro K ck
    obtain ⟨R,bnd⟩ := isBounded_iff_forall_norm_le.mp (proper.isCompact_preimage ck).isBounded
    refine ⟨|R|+1,by change 0≤|R|+1; positivity,fun hit=>?_⟩
    have far := bnd (-(|R|+1)-1) hit
    rw [Real.norm_eq_abs,abs_of_neg (by linarith [abs_nonneg R])] at far
    linarith [le_abs_self R]

/-- Directly on the original surface, both physical arms occur at all generic
sufficiently high or low levels. On every component there the imaginary coordinate
of the genuine complex height is one-to-one and its range is an interval. -/
theorem PaperSurface.generic_high_actual_levels_supply_BB_arms (s:PaperSurface) (F:HelicoidSpatialFrame) :
    let H := fun q => F.homeo (s.position q) 2
    ∃ W:s.carrier→ℂ, (∀q,(W q).re=H q) ∧ ∃ B:Set ℝ, B.Countable ∧ ∃ d:ℝ,
        ∀ c:ℝ,d < |c| → c∉B →
          Nonempty (BBHorizontalLevelArms s.carrier W c) ∧
            ∀p:H ⁻¹' {c},let D:=connectedComponent p
              let v:=fun q:D => (W q.val.val).im
              IsOpenEmbedding v ∧ Convex ℝ (range v) ∧
                ∃ e:ℝ≃ₜD,IsClosedEmbedding (fun t=> (e t).val.val) ∧ IsProperMap (fun t=> (e t).val.val) := by
  intro H
  obtain ⟨K,compact,all⟩ := s.all_end_level_components_escape_and_generic_ones_are_proper_lines
  obtain ⟨W,realPart,_,B,count,lines⟩ := all F
  have ch : Continuous H := (continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  obtain ⟨d,bound⟩ := isBounded_iff_forall_norm_le.mp (compact.image ch).isBounded
  refine ⟨W,realPart,B,count,d,?_⟩
  intro c big cb
  have off (p:H ⁻¹' {c}) : p.val∉K := by
    intro h
    have bounded := bound (H p.val) ⟨p.val,h,rfl⟩
    rw [show H p.val=c from p.property,Real.norm_eq_abs] at bounded
    exact big.not_ge bounded
  have level (p:H ⁻¹' {c}) :
      let D:=connectedComponent p
      let v:=fun q:D => (W q.val.val).im
      IsOpenEmbedding v ∧ Convex ℝ (range v) ∧
        ∃ e:ℝ≃ₜD,IsClosedEmbedding (fun t=> (e t).val.val) ∧ IsProperMap (fun t=> (e t).val.val) := by
    obtain ⟨ve,conv,e,_,_⟩ := (lines c p (fun q _=>off q)).2 cb
    have closed : IsClosed (H ⁻¹' {c}) := isClosed_singleton.preimage ch
    have emb : IsClosedEmbedding (fun t=>(e t).val.val) :=
      (closed.isClosedEmbedding_subtypeVal.comp isClosed_connectedComponent.isClosedEmbedding_subtypeVal).comp e.isClosedEmbedding
    exact ⟨ve,conv,e,emb,emb.isProperMap⟩
  obtain ⟨w,ht⟩ := s.frame_height_surjective F c
  let p : H ⁻¹' {c} := ⟨w,ht⟩
  obtain ⟨_,_,e,emb,proper⟩ := level p
  exact ⟨real_proper_height_trace_gives_BB_arms W c _ proper emb.injective (fun t => (realPart _).trans (e t).val.property),level⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.real_proper_height_trace_gives_BB_arms
#print axioms TwoAxisHelicoid.Paper.PaperSurface.generic_high_actual_levels_supply_BB_arms
