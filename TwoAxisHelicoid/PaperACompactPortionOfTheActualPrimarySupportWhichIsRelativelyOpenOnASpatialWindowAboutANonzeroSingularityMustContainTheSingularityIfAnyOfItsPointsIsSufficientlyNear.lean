import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
import TwoAxisHelicoid.PaperCompactConnectedWindowIsolation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- On every fixed window about a nonzero original curvature singularity, all nearby
support belongs to the same component in the following precise compact-separation
sense. No curvature bound or positive level condition on the marked point is required. -/
theorem at_any_nonzero_original_singularity_every_compact_portion_of_true_limit_support_relatively_open_in_a_closed_ball_that_reaches_its_smaller_ball_must_contain_the_singularity :
    ∃ε>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a),
      ∀{w:E3},w∈D.P → w≠0 → ∀{r:ℝ},0<r → r≤‖w‖/2 →
      ∀{K:Set E3},IsCompact K →
      (∀y∈K∩closedBall w r,∀ᶠ z in 𝓝 y,z∈D.L → z∈K) →
      ∀{x:E3},x∈D.L → x∈K → dist x w<ε*r → w∈K:=by
  obtain ⟨ε,ep,es,disks⟩:=raw_singular_samples_in_one_original_disk
  refine ⟨ε,ep,?_⟩
  intro s core a D w singular nz r rp far K ck capture x xl xk dx
  by_contra absent
  obtain ⟨δ,dp,away⟩:=Metric.mem_nhds_iff.mp (ck.isClosed.isOpen_compl.mem_nhds absent)
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let W:=closedBall w r
  let C:=K∩W
  let E:=closure ((W∩D.L)\K)
  let O:=(closedBall w (δ/2))ᶜ
  have inO:C⊆O:=by
    intro z hz h
    exact away (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (half_lt_self dp))) hz.1
  have sep:Disjoint C E:=Set.disjoint_left.mpr (by
    intro y hy bad
    obtain ⟨z,hz,hz'⟩:=mem_closure_iff_nhds.mp bad _ (capture y hy)
    exact hz'.2 (hz hz'.1.2))
  have split:W∩D.L⊆C∪E:=by
    intro z hz
    by_cases zk:z∈K
    · exact Or.inl ⟨zk,hz.1⟩
    · exact Or.inr (subset_closure ⟨hz,zk⟩)
  obtain ⟨U,uo,cu,_,trap⟩:=captured_connected_pieces_in_compact_window
    (isCompact_closedBall w r) (ck.isClosed.inter isClosed_closedBall) isClosed_closure split sep isClosed_closedBall.isOpen_compl inO X D.outside
  have er:ε*r≤r:=by simpa using mul_le_mul_of_nonneg_right (show ε≤1 by linarith only [es]) rp.le
  have xu:x∈U:=cu ⟨xk,mem_closedBall.mpr (dx.le.trans er)⟩
  have got:=D.hits x xl (U∩ball w (ε*r)) ((uo.inter isOpen_ball).mem_nhds ⟨xu,dx⟩)
  let m:=min (δ/2) (ε*r)
  have mp:0 < m:=lt_min (half_pos dp) (mul_pos ep rp)
  obtain ⟨i,piece,trap',⟨q,qu,qn⟩,⟨b,bn,_⟩⟩:=((disks s D.atlas.positive D.marks.shrinks w nz (D.singular w singular) r rp far).and
    (trap.and (got.and (D.singular w singular (ball w m) (ball_mem_nhds _ mp) 0)))).exists
  obtain ⟨t,ts,p,_,_,enters⟩:=piece
  let Z:=coordinateToEuclidean ∘ (fun q:s.carrier=>a i • s.position q)
  have eq:Z=X i:=funext (fun q=>map_smul _ _ _)
  let V:=connectedComponentIn (Z ⁻¹' ball w t) p
  have qv:q∈V:=enters q (by change Z q∈_;rw [eq];exact qn)
  have bv:b∈V:=enters b (by change Z b∈_;rw [eq];exact ball_subset_ball (min_le_right _ _) bn)
  have cz:Continuous Z:=coordinateToEuclidean.continuous.comp (s.closedEmbedding.continuous.const_smul (a i))
  have cap:=trap' (Z '' V) (isPreconnected_connectedComponentIn.image _ cz.continuousOn)
    (image_subset_iff.mpr ((connectedComponentIn_subset _ _).trans (preimage_mono ((ball_subset_ball ts.2.le).trans ball_subset_closedBall))))
    (by rw [eq];exact image_subset_range ..) ⟨Z q,⟨q,qv,rfl⟩,by rw [eq];exact qu⟩
  exact cap ⟨b,bv,rfl⟩ (by change Z b∈closedBall w (δ/2);rw [eq];exact ball_subset_closedBall (ball_subset_ball (min_le_left _ _) bn))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_any_nonzero_original_singularity_every_compact_portion_of_true_limit_support_relatively_open_in_a_closed_ball_that_reaches_its_smaller_ball_must_contain_the_singularity
