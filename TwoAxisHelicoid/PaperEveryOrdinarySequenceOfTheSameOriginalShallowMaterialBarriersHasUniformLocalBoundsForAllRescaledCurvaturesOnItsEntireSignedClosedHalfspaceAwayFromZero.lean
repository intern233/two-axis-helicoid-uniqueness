import TwoAxisHelicoid.PaperEveryRawAtlasAlongAnOrdinaryOriginalBarrierSequenceHasUniformlyVanishingCurvatureAndParallelMaterialNormalsOnTheWholeClosedInnerStrip
import TwoAxisHelicoid.PaperEveryFirstMergerSuppliesOneOrdinaryIntermediateOriginalSequenceWithCoherentShallowAnalyticBarriersOnAllGrowingProjectionDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Uniform local boundedness throughout the entire closed halfspace is an
ordinary-sequence assertion. It applies also beyond the unit barrier and to
all material components which meet the compact window. -/
theorem an_ordinary_coherent_material_barrier_sequence_has_locally_uniform_rescaled_curvature_on_the_entire_signed_halfspace_without_the_core
    (s:PaperSurface){d:ℕ→ℝ}(positive:∀i,0<d i)(shrinks:Tendsto d atTop (𝓝 0))
    {m:E3}(unit:‖m‖=1){σ:ℝ}(sg:σ=1 ∨ σ= -1)(ψ:ℕ→ℂ→s.carrier)
    (anchor:∀i,d i • coordinateToEuclidean (s.position (ψ i 0))=σ • m)
    (bar:∀K>0,∀η>0,∀ᶠ i in atTop,
        let X:=fun p=>d i • coordinateToEuclidean (s.position p)
        let g:=fun z=>inner ℝ m (X (ψ i z))
        ContinuousOn (ψ i) (ball 0 K) ∧ (∀z∈ball (0:ℂ) K,AnalyticAt ℝ g z) ∧
        ∀z∈ball (0:ℂ) K,|g z-σ|<η ∧ X (ψ i z)=concentrationPlaneInclusion unit z+g z • m)
    {K:Set E3}(ck:IsCompact K)(nk:(0:E3)∉K)(levels:∀v∈K,0≤σ*inner ℝ v m):
    ∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,d i • coordinateToEuclidean (s.position q)∈K→
      surfaceCurvatureScale (fun w=>d i • s.position w) q≤B:=by
  let X:=fun i (p:s.carrier)=>d i • coordinateToEuclidean (s.position p)
  by_contra no
  have rows(n:ℕ):∃ᶠ i in atTop,∃q:s.carrier,X i q∈K ∧ (n:ℝ)<surfaceCurvatureScale (fun w=>d i • s.position w) q:=by
    have bad:=mt (fun h=>Exists.intro (n:ℝ) h) no
    exact (not_eventually.mp bad).mono fun i fail=>by
      push Not at fail
      exact fail
  obtain ⟨f,inc,marked⟩:=extraction_forall_of_frequently rows
  choose p pk large using marked
  obtain ⟨x,xk,h,hi,lim⟩:=ck.tendsto_subseq (fun n=>pk n)
  let b:=d ∘ f ∘ h
  have bz:Tendsto b atTop (𝓝 0):=shrinks.comp (inc.tendsto_atTop.comp hi.tendsto_atTop)
  obtain ⟨k,S,L,l,ki,_,_,zero,_,fine,blow,reg,hits,off,⟨A⟩,_⟩:=
    paper_raw_blowdown_regular_atlas s b (fun i=>positive _) bz
  have fk:=(inc.tendsto_atTop.comp hi.tendsto_atTop).comp ki.tendsto_atTop
  obtain ⟨neg,_⟩:=all_actual_raw_extractions_of_coherent_material_barriers_control_original_curvature_and_normals_across_the_whole_inner_slab s A fine (bz.comp ki.tendsto_atTop) blow reg hits off zero unit sg (fun i=>ψ (f (h (k i)))) (fun i=>anchor _) (by
    intro T tp ε hp
    filter_upwards [fk.eventually (bar T tp ε hp)] with i row
    exact row)
  have free:x∉S:=fun xs=>(neg x xs (fun e=>nk (e ▸ xk))).not_ge (levels x xk)
  obtain ⟨V,near,B,bounded⟩:=reg x free
  obtain ⟨n,nb⟩:=exists_nat_gt B
  obtain ⟨i,atV,bd,far⟩:=(((lim.comp ki.tendsto_atTop).eventually near).and (bounded.and ((hi.tendsto_atTop.comp ki.tendsto_atTop).eventually_ge_atTop n))).exists
  have up:=bd (p (h (k i))) atV
  have le:(n:ℝ)≤h (k i):=by exact_mod_cast far
  exact (large (h (k i))).not_ge (up.trans (nb.le.trans le))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_ordinary_coherent_material_barrier_sequence_has_locally_uniform_rescaled_curvature_on_the_entire_signed_halfspace_without_the_core
