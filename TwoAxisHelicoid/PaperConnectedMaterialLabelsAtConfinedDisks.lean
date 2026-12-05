import TwoAxisHelicoid.PaperEscapingMaterialLimitFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology

/-- Small spatial balls whose samples lie in connected material pieces
have connected ideal fibers, even when those pieces have unbounded length. -/
theorem material_limit_fiber_connected_of_confined_pieces
    {E Q G:Type*}[PseudoMetricSpace E][MetricSpace G][Nonempty Q]
    (l:Ultrafilter ℕ)(fine:(l:Filter ℕ)≤atTop)(X:ℕ→Q→E)(g:Q→G)(x:E)
    (labels:∀q:ℕ→Q,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 x)→∃u:G,Tendsto (fun i=>g (q i)) (l:Filter ℕ) (𝓝 u))
    (hits:∀b>0,∀ᶠ i in (l:Filter ℕ),∃q,dist (X i q) x<b)
    (bridge:∀R>0,∃r>0,∀ᶠ i in (l:Filter ℕ),∀p q:Q,dist (X i p) x<r→dist (X i q) x<r→
      ∃C:Set G,IsPreconnected C ∧ g p∈C ∧ g q∈C ∧ C⊆g '' {z:Q|dist (X i z) x<R}):
    IsConnected (materialLimitFiber l X g x):=by
  let F:=materialLimitFiber l X g x
  have cl:IsClosed F:=material_limit_fiber_is_closed l fine X g x
  have uniform{U:Set G}(op:IsOpen U)(cover:F⊆U):∃r>0,∀ᶠ i in (l:Filter ℕ),∀q:Q,dist (X i q) x<r→g q∈U:=
    material_limit_fiber_eventually_in_open l fine X g x labels op cover
  constructor
  · by_contra empty
    have sub:F⊆∅:=fun z hz=>empty ⟨z,hz⟩
    obtain ⟨r,rp,im⟩:=uniform isOpen_empty sub
    obtain ⟨i,none,q,inside⟩:=(im.and (hits r rp)).exists
    exact none q inside
  · rw [isPreconnected_iff_subset_of_fully_disjoint_closed cl]
    intro D T cd ct cov dis
    by_contra neither
    push Not at neither
    obtain ⟨v,⟨p,px,pv⟩,outD⟩:=not_subset.mp neither.1
    obtain ⟨u,⟨q,qx,qu⟩,outT⟩:=not_subset.mp neither.2
    have vt:v∈T:=(cov ⟨p,px,pv⟩).resolve_left outD
    have ud:u∈D:=(cov ⟨q,qx,qu⟩).resolve_right outT
    obtain ⟨U,V,ou,ov,hdu,htv,apart⟩:=normal_separation cd ct dis
    obtain ⟨R,rp,small⟩:=uniform (ou.union ov) (cov.trans (union_subset_union hdu htv))
    obtain ⟨r,pos,b⟩:=bridge R rp
    obtain ⟨i,near,disc,hp,hq,pV,qU⟩:=(small.and (b.and ((px.eventually (ball_mem_nhds x pos)).and
      ((qx.eventually (ball_mem_nhds x pos)).and ((pv.eventually (ov.mem_nhds (htv vt))).and (qu.eventually (ou.mem_nhds (hdu ud)))))))).exists
    obtain ⟨C,cc,insideP,insideQ,im⟩:=disc (p i) (q i) hp hq
    have all:C⊆U∪V:=by
      intro w hw
      obtain ⟨z,nearby,rfl⟩:=im hw
      exact near z nearby
    exact Set.disjoint_left.mp apart (cc.subset_left_of_subset_union ou ov apart all ⟨g (q i),insideQ,qU⟩ insideP) pV
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_limit_fiber_connected_of_confined_pieces
