import TwoAxisHelicoid.PaperIntrinsicAnalyticHeightPair
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Function Complex Topology
open scoped Topology

/-- On a noncompact connected surface with a global harmonic conjugate,
no component of any height slice is compact, including a singular level
with arbitrarily branched height critical points. -/
theorem HasSignedHolomorphicHeightCharts.no_compact_component {M : Type*}
    [TopologicalSpace M] [PreconnectedSpace M] {u v : M → ℝ}
    (hs : HasSignedHolomorphicHeightCharts u v) (vc : Continuous v)
    (noncompact : ¬ IsCompact (univ : Set M)) (p : M) :
    ¬ IsCompact (connectedComponentIn {q | u q = u p} p) := by
  let L := {q | u q = u p}
  let K := connectedComponentIn L p
  intro compact
  have pc : p∈K := mem_connectedComponentIn (show p∈L from rfl)
  obtain ⟨q,kq,max⟩ := compact.exists_isMaxOn ⟨p,pc⟩ vc.continuousOn
  have height : u q = u p := connectedComponentIn_subset L p kq
  obtain ⟨e,s,src,sign,an⟩ := hs q
  let f := intrinsicComplexHeightPair u v s ∘ e.symm
  let c := e q
  have cs : c∈e.target := e.map_source src
  have inv : e.symm c = q := e.left_inv src
  have non : ¬ ∀ᶠ w in 𝓝 c, f w = f c := by
    intro con
    have germ : u =ᶠ[𝓝 q] fun _ => u q := by
      filter_upwards [(e.continuousAt src).eventually con,e.open_source.mem_nhds src] with y h ys
      have eq := congrArg re h
      simpa only [f,Function.comp_apply,intrinsicComplexHeightPair_re,e.left_inv ys,inv,c,e.left_inv src] using eq
    have glob := hs.continue_constant_height germ
    have all : L = univ := eq_univ_of_forall (fun z => (glob z).trans height)
    apply noncompact
    convert compact using 1
    change univ = connectedComponentIn L p
    rw [all]
    exact (isPreconnected_univ.connectedComponentIn (mem_univ p)).symm
  obtain ⟨γ,d,k,base,dp,kp,cγ,gain⟩ := analytic_height_has_signed_level_ray an non s
  have small := ball_mem_nhds (0:ℝ) dp
  have target := ((cγ 0 (mem_ball_self dp)).continuousAt small).preimage_mem_nhds (show e.target ∈ 𝓝 (γ 0) by rw [base]; exact e.open_target.mem_nhds cs)
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem target small)
  let α := e.symm ∘ γ
  have baseQ : α 0 = q := (congrArg e.symm base).trans inv
  have cg : ContinuousOn α (ball 0 r) := e.continuousOn_symm.comp (cγ.mono fun _ ht => (sub ht).2) (fun _ ht => (sub ht).1)
  have along (t : ℝ) (ht : t∈ball 0 r) : u (α t)=u q ∧ s * v (α t) = s * v q + s*t^k := by
    simpa only [f,Function.comp_apply,intrinsicComplexHeightPair_re,intrinsicComplexHeightPair_im,e.left_inv src,α] using gain t (sub ht).2
  have inside : α '' ball 0 r ⊆ K := by
    change _ ⊆ connectedComponentIn L p
    rw [connectedComponentIn_eq kq]
    exact ((convex_ball (0 : ℝ) r).isPreconnected.image α cg).subset_connectedComponentIn ⟨0,mem_ball_self rp,baseQ⟩
      (by rintro _ ⟨t,ht,rfl⟩; exact (along t ht).1.trans height)
  have ht : r/2 ∈ ball (0:ℝ) r := by
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos (half_pos rp)]
    exact half_lt_self rp
  have max' : v (α (r/2)) ≤ v q := max (inside ⟨r/2,ht,rfl⟩)
  have g := (along (r/2) ht).2
  have pos := pow_pos (half_pos rp) k
  rcases sign with h|h <;> rw [h] at g <;> linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.HasSignedHolomorphicHeightCharts.no_compact_component
