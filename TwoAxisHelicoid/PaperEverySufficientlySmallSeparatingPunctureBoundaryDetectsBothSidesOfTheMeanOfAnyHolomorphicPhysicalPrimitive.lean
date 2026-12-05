import TwoAxisHelicoid.PaperTheRealPartOfASingleValuedHolomorphicPrimitiveOnAPuncturedDiskHasTheSameAverageOnEveryConcentricCircle
import Mathlib.Analysis.Complex.AbsMax
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Real
open scoped Topology

/-- No cofinal collection of possibly nonsmooth material separators can keep
the real part of a holomorphic puncture primitive strictly above its circle
mean by a fixed amount. No parametrization or nesting of the boundaries is
needed. -/
theorem every_sufficiently_small_enclosing_material_boundary_meets_a_fixed_lower_halfplane_for_a_single_valued_holomorphic_primitive
    {ι:Type*}{l:Filter ι}{R:ℝ}(pR:0<R)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<R})
    (U:ι→Set ℂ)(op:∀i,IsOpen (U i))(owns:∀i,(0:ℂ)∈U i)
    (sh:∀δ>0,∀ᶠ i in l,closure (U i)⊆ball 0 δ):
    ∃m:ℝ,∀b>m,∀ᶠ i in l,∃z∈frontier (U i),(F z).re≤b:=by
  obtain ⟨m,mean⟩:=a_common_lower_bound_on_any_circle_bounds_the_same_real_mean_of_a_holomorphic_puncture pR F an
  refine ⟨m,?_⟩
  intro b hb
  by_contra no
  have bad:=Filter.not_eventually.mp no
  obtain ⟨i,hi,small⟩:=(bad.and_eventually (sh R pR)).exists
  obtain ⟨δ,dpos,within⟩:=Metric.mem_nhds_iff.mp ((op i).mem_nhds (owns i))
  let r:=min (δ/2) (R/2)
  have rp:0<r:=lt_min (half_pos dpos) (half_pos pR)
  obtain ⟨j,hj,tiny⟩:=(bad.and_eventually (sh r rp)).exists
  let A:=U i ∩ (U j)ᶜ
  have encl:closure A⊆closure (U i) ∩ (U j)ᶜ:=closure_minimal
    (inter_subset_inter subset_closure subset_rfl) (isClosed_closure.inter (op j).isClosed_compl)
  have valid:closure A⊆{z:ℂ|0<‖z‖ ∧ ‖z‖<R}:=by
    intro z hz
    obtain ⟨left,right⟩:=encl hz
    exact ⟨norm_pos_iff.mpr (fun e=>right (e ▸ owns j)),mem_ball_zero_iff.mp (small left)⟩
  let G:=fun z=>Complex.exp (-(F z))
  have bound:∀z∈frontier A,‖G z‖≤Real.exp (-b):=by
    intro z hz
    have e:=frontier_inter_subset (U i) (U j)ᶜ hz
    rw [frontier_compl] at e
    have ge:b≤(F z).re:=by
      rcases e with h|h
      · exact le_of_not_ge (fun small=>hi ⟨z,h.1,small⟩)
      · exact le_of_not_ge (fun small=>hj ⟨z,h.2,small⟩)
    simpa [G,Complex.norm_exp] using Real.exp_le_exp.mpr (neg_le_neg ge)
  have bd:Bornology.IsBounded A:=isBounded_ball.subset
    (fun z hz=>small (subset_closure (show z∈U i from hz.1)))
  have hd:DiffContOnCl ℂ G A:=DifferentiableOn.diffContOnCl (fun z hz=>
    (Complex.differentiableAt_exp.comp z (an z (valid hz)).differentiableAt.neg).differentiableWithinAt)
  apply hb.not_ge ((mean r rp (min_le_right _ _)).2 b ?_)
  intro z ez
  have zi:z∈U i:=within (mem_ball_zero_iff.mpr (ez.trans_lt ((min_le_left _ _).trans_lt (half_lt_self dpos))))
  have zj:z∉U j:=fun mem=>ez.not_lt (mem_ball_zero_iff.mp (tiny (subset_closure mem)))
  have est:=Complex.norm_le_of_forall_mem_frontier_norm_le bd hd bound
    (subset_closure (show z∈A from ⟨zi,zj⟩))
  simpa [G,Complex.norm_exp] using est

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_small_enclosing_material_boundary_meets_a_fixed_lower_halfplane_for_a_single_valued_holomorphic_primitive
