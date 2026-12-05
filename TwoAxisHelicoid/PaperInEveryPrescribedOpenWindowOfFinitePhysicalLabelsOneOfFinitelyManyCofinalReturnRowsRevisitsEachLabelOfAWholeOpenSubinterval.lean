import TwoAxisHelicoid.PaperEveryCofinalSequenceOfLowSupportSamplesHasACofinalSubsequenceInOneFixedTrueOrientedReturnOrbitFromTheSameFiniteFirstFiberBand
import Mathlib.Topology.Baire.Lemmas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
/-- Finitely many histories whose cofinal cluster labels cover the real line include one fixed history with a nondegenerate open interval of recurrent finite labels. -/
theorem in_every_prescribed_finite_open_label_window_one_of_finitely_many_cofinal_turn_histories_revisits_the_entirety_of_a_nonempty_subinterval
    {ι:Type*}[Finite ι](u:ι→ℕ→ℝ)
    (hit:∀b:ℝ,∃i:ι,∃k:ℕ→ℕ,Tendsto k atTop atTop ∧ Tendsto (u i ∘ k) atTop (𝓝 b)):
    ∀U:Set ℝ,IsOpen U→U.Nonempty→∃i:ι,∃b r:ℝ,0<r ∧ ball b r⊆U ∧ ∀c∈ball b r,∃k:ℕ→ℕ,StrictMono k ∧ Tendsto (u i ∘ k) atTop (𝓝 c):=by
  let B(i:ι):Set ℝ:=⋂n:ℕ,closure (u i '' Ici n)
  have cl(i:ι):IsClosed (B i):=isClosed_iInter (fun _=>isClosed_closure)
  have full:⋃i,B i=univ:=by
    apply eq_univ_of_forall
    intro b
    obtain ⟨i,k,cof,conv⟩:=hit b
    apply mem_iUnion.mpr
    refine ⟨i,mem_iInter.mpr ?_⟩
    intro n
    apply mem_closure_of_tendsto conv
    filter_upwards [cof (Ici_mem_atTop n)] with j hj
    exact mem_image_of_mem _ hj
  intro U op non
  have den:=dense_iUnion_interior_of_closed cl full
  obtain ⟨b,bU,bi'⟩:=den.inter_open_nonempty U op non
  obtain ⟨i,bi⟩:=mem_iUnion.mp bi'
  have both:U∩interior (B i)∈𝓝 b:=inter_mem (op.mem_nhds bU) (isOpen_interior.mem_nhds bi)
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp both
  refine ⟨i,b,r,rp,fun c hc=>(sub hc).1,?_⟩
  intro c hc
  have cB:c∈B i:=interior_subset (sub hc).2
  have limit:MapClusterPt c atTop (u i):=by
    rw [mapClusterPt_def,clusterPt_iff_forall_mem_closure]
    intro s hs
    obtain ⟨n,hN⟩:=eventually_atTop.mp (show ∀ᶠ k in atTop,u i k∈s from hs)
    apply closure_mono (t:=(s:Set ℝ)) (s:=u i '' Ici n) ?_ (mem_iInter.mp cB n)
    rintro _ ⟨k,hk,rfl⟩
    exact hN k hk
  exact limit.tendsto_subseq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_every_prescribed_finite_open_label_window_one_of_finitely_many_cofinal_turn_histories_revisits_the_entirety_of_a_nonempty_subinterval
