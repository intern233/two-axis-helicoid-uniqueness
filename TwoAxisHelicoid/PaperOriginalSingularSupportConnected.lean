import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
import TwoAxisHelicoid.PaperConnectedSupportCompactLimit

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- All support points in one sufficiently small ball about a nonzero
singularity lie in the same connected component of the true support
inside a prescribed larger closed ball. The radii are in a uniform ratio. -/
theorem raw_nonzero_singularity_support_connected_at_uniform_scales :
    ∃ε:ℝ,0<ε ∧ ε≤1/4 ∧ ∀(s:PaperSurface) {a:ℕ→ℝ},(∀n,0<a n)→Tendsto a atTop (𝓝 0)→
      ∀(L:Set E3),IsClosed L→
      (∀x∈L,∀V∈𝓝 x,∀ᶠ n in atTop,∃p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)→
      (∀x∉L,∃V∈𝓝 x,∀ᶠ n in atTop,∀p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V)→
      ∀z:E3,z≠0 →
      (∀V∈𝓝 z,∀K:ℝ,∀ᶠ n in atTop,∃p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V ∧
        K < surfaceCurvatureScale (fun t=>a n • s.position t) p) →
      ∀R:ℝ,0<R→R≤‖z‖/2→ball z (ε*R)∩L⊆connectedComponentIn (closedBall z R ∩ L) z:=by
  obtain ⟨ε,ep,es,disk⟩:=raw_singular_samples_in_one_original_disk
  refine ⟨ε,ep,es,?_⟩
  intro s a pos shrinks L cL hits outside z zn singular R rp rd y hy
  let X(n:ℕ)(q:s.carrier):=a n • coordinateToEuclidean (s.position q)
  have cont(n:ℕ):Continuous (X n):=by
    change Continuous (fun q:s.carrier=>a n • coordinateToEuclidean (s.position q))
    exact (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a n)
  have zL:z∈L:=by
    by_contra out
    obtain ⟨V,nb,off⟩:=outside z out
    obtain ⟨n,⟨p,loc,_⟩,no⟩:=((singular V nb 0).and off).exists
    exact no p loc
  have sp:0<ε*R:=mul_pos ep rp
  have less:ε*R≤R:=by nlinarith [mul_le_mul_of_nonneg_right es rp.le]
  apply connected_component_of_confined_surface_bridges X L cL outside (isCompact_closedBall z R)
    ⟨mem_closedBall_self rp.le,zL⟩ ⟨(ball_subset_closedBall.trans (closedBall_subset_closedBall less)) hy.1,hy.2⟩
  intro U nb V nb'
  have iz:U∩ball z (ε*R)∈𝓝 z:=inter_mem nb (ball_mem_nhds _ sp)
  have iy:V∩ball z (ε*R)∈𝓝 y:=inter_mem nb' (isOpen_ball.mem_nhds hy.1)
  apply Filter.Eventually.frequently
  filter_upwards [disk s pos shrinks z zn singular R rp rd,hits z zL _ iz,hits y hy.2 _ iy] with n E nearZ nearY
  obtain ⟨t,ts,p,_,_,inOne⟩:=E
  obtain ⟨u,uu,ul⟩:=nearZ
  obtain ⟨v,vv,vl⟩:=nearY
  have eq:coordinateToEuclidean ∘ (fun q=>a n • s.position q)=X n:=by funext q;exact map_smul _ _ _
  rw [eq] at inOne
  let D:=connectedComponentIn ((X n) ⁻¹' ball z t) p
  refine ⟨X n '' D,isPreconnected_connectedComponentIn.image _ (cont n).continuousOn,?_,
    ⟨_,⟨u,inOne u ul,rfl⟩,uu⟩,⟨_,⟨v,inOne v vl,rfl⟩,vv⟩⟩
  rintro _ ⟨w,wd,rfl⟩
  have loc:X n w∈ball z t:=connectedComponentIn_subset ((X n) ⁻¹' ball z t) p wd
  exact ⟨ball_subset_closedBall (ball_subset_ball ts.2.le loc),mem_range_self w⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonzero_singularity_support_connected_at_uniform_scales
