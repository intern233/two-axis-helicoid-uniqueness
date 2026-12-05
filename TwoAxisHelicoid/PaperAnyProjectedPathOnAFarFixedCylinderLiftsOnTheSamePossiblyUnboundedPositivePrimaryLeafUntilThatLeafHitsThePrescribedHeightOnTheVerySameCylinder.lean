import TwoAxisHelicoid.PaperEachLowExteriorPointOfAnyPositiveFirstMergerLeafEvenWithUnboundedHeightStartsAProportionalProjectionSectionWhoseHeightIsControlledByTheSeedAlone
import TwoAxisHelicoid.PaperAUniformTimeSubdivisionGluesLocalHeightControlledLiftsForArbitraryIndexedPhysicalPaths
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- On a far cylinder in a primary gap, a one-sided leaf either reaches
the target height right on that cylinder or lifts *every* circular path
from its seed while staying on the lower side of the target height. -/
theorem any_far_cylinder_path_lifts_on_the_same_positive_first_merger_leaf_below_the_target_unless_that_leaf_meets_the_target_on_the_same_cylinder
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)
    (P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|){c:ℝ}(_cp:0<c):
    ∃R>0,∀y∈D.L\D.P,R<‖P y‖ → inner ℝ y n∈Ioo (0:ℝ) c →
    (∃v∈D.atlas.leaf y,inner ℝ v n=c ∧ ‖P v‖=‖P y‖) ∨
    ∀β:C(unitInterval,ℂ),β 0=P y → (∀u,‖β u‖=‖P y‖) →
      ∃γ:C(unitInterval,E3),γ 0=y ∧ ∀t,γ t∈D.atlas.leaf y ∧ P (γ t)=β t ∧ inner ℝ (γ t) n<c := by
  classical
  obtain ⟨B,bp,ρ,rp,δ,dp,chart⟩:=on_every_actual_positive_first_merger_leaf_a_low_exterior_seed_has_a_proportional_horizontal_projection_section_with_height_at_most_eight_times_its_starting_height D flat
  let R:=max B (c/δ)
  have Rp:0<R:=bp.trans_le (le_max_left _ _)
  refine ⟨R,Rp,?_⟩
  intro y yr far yh
  by_cases hit:∃v∈D.atlas.leaf y,inner ℝ v n=c ∧ ‖P v‖=‖P y‖
  · exact Or.inl hit
  right
  intro β start radius
  let h:=fun v:E3=>inner ℝ v n
  let T:=innerSL ℝ n
  have act(v:E3):T v=h v:=real_inner_comm v n
  have positive:∀q∈D.atlas.leaf y,0<h q:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr yh.1.ne').resolve_right (fun bad=>yh.1.asymm (bad y (D.atlas.mem_leaf_self _)))
  let rel:=fun (u:unitInterval) q=>q∈D.atlas.leaf y ∧ ‖P q‖=‖P y‖ ∧ (P q=β u ∨ c≤h q)
  let r:=ρ*‖P y‖
  have rpos:0<r:=mul_pos rp (Rp.trans far)
  obtain ⟨k,_,glue⟩:=a_fixed_subdivision_of_time_glues_controlled_local_lifts_of_any_continuous_family_of_paths β rpos
  have initial:rel 0 y:=⟨D.atlas.mem_leaf_self y,rfl,Or.inl start.symm⟩
  obtain ⟨γ,g0,all⟩:=glue rel (fun _=>0) y (δ:=0) le_rfl initial (by
    intro t q info _
    obtain ⟨qy,same,choice⟩:=info
    by_cases high:c≤h q
    · exact ⟨fun _=>q,continuousOn_const,rfl,fun _ _=>⟨⟨qy,same,Or.inr high⟩,by simp⟩⟩
    have below:h q<c:=lt_of_not_ge high
    have point:P q=β t:=choice.resolve_right high
    have drop:‖P y‖≤‖q‖:=same ▸ pn q
    have big:R<‖q‖:=far.trans_le drop
    have small:T q<δ*‖q‖:=by
      rw [act]
      exact below.trans (by simpa only [mul_comm δ] using (div_lt_iff₀ dp).mp ((le_max_right B (c/δ)).trans_lt big))
    have eq:D.atlas.leaf q=D.atlas.leaf y:=(D.atlas.leaf_eq_or_disjoint q y).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) qy
    obtain ⟨F,fc,center,proj⟩:=chart q (D.atlas.leaf_subset_regular yr qy) ((le_max_left _ _).trans_lt big) P T act (fun v=>by rw [act];exact split v) (fun z hz=>by rw [act];exact positive _ (eq ▸ hz)) small
    let U:=β ⁻¹' ball (β t) r
    have into(j:unitInterval)(hj:j∈U):β j∈ball (P q) (ρ*‖q‖):=by
      rw [point]; exact ball_subset_ball (mul_le_mul_of_nonneg_left drop rp.le) hj
    let f(j:unitInterval):E3:=if hj:j∈U then F ⟨β j,into j hj⟩ else q
    have cs:Continuous (fun j:U=>(⟨β j.val,into _ j.property⟩:ball (P q) (ρ*‖q‖))):=Continuous.subtype_mk (β.continuous.comp continuous_subtype_val) _
    have cont:ContinuousOn f U:=by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (fc.comp cs).congr (fun j=>by simp [f,j.property])
    have ts:t∈U:=mem_ball_self rpos
    refine ⟨f,cont,?_,?_⟩
    · rw [show f t=F ⟨β t,into t ts⟩ from dite_eq_left ts];exact center _ point.symm
    · intro j close
      have ju:j∈U:=mem_ball.mpr close
      rw [show f j=F ⟨β j,into j ju⟩ from dite_eq_left ju]
      obtain ⟨leaf,pr,_⟩:=proj (⟨β j,into j ju⟩:ball (P q) (ρ*‖q‖))
      exact ⟨⟨eq ▸ leaf,(congrArg norm pr).trans (radius _),Or.inl pr⟩,by simp⟩)
  refine ⟨γ,g0,?_⟩
  have hc:Continuous h:=continuous_id.inner continuous_const
  intro t
  obtain ⟨inside,same,choice⟩:=(all t).1
  have below:h (γ t)<c:=by
    by_contra! above
    obtain ⟨j,eq⟩:=intermediate_value_univ (f:=fun j=>h (γ j)) 0 t (hc.comp γ.continuous) ⟨g0 ▸ yh.2.le,above⟩
    exact hit ⟨γ j,(all j).1.1,eq,(all j).1.2.1⟩
  exact ⟨inside,choice.resolve_right below.not_ge,below⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_far_cylinder_path_lifts_on_the_same_positive_first_merger_leaf_below_the_target_unless_that_leaf_meets_the_target_on_the_same_cylinder
