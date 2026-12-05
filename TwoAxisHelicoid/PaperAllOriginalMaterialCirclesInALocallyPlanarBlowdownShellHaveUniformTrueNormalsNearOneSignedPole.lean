import TwoAxisHelicoid.PaperAWholeOpenPortionOfAnUnmarkedBlowdownConfinedToAnAffinePlaneIsRegularAwayFromTheOriginAndHasThatPlaneNormal
import TwoAxisHelicoid.PaperUniformSeedNeighborhood
import TwoAxisHelicoid.PaperPreconnectedNormalSignChoice
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- Along a specified true planar portion, all original normals on a
compact set approach its unoriented normal uniformly. Each connected
material circle in this region chooses just one sign. -/
theorem every_connected_material_circle_in_a_planar_blowdown_shell_has_one_uniform_signed_original_normal
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}(un:‖n‖=1){U:Set E3}(op:IsOpen U)(planar:∀x∈L,x∈U→inner ℝ x n=0)
    {K:Set E3}(ck:IsCompact K)(ku:K⊆U)(away:∀x∈K,x≠0){ε:ℝ}(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ᶠ i in (l:Filter ℕ),∀g:sphere (0:ℂ) 1→s.carrier,Continuous g→(∀z,a i • X (g z)∈K)→
      (∀z,dist (N (X (g z))) n<ε) ∨ (∀z,dist (N (X (g z))) (-n)<ε):=by
  intro X
  let Y:=fun i (q:s.carrier)=>a i • X q
  let r:=min ε 1
  have rp:0<r:=lt_min ep zero_lt_one
  let prop:=fun (_:ℕ) (q:s.carrier)=>coreNormalDistance (N (X q)) n<r
  let _ : Nonempty s.carrier:=s.topologicalType.surjective.nonempty
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have seq(z:E3)(zk:z∈K)(q:ℕ→s.carrier)(lim:Tendsto (fun i=>Y i (q i)) (l:Filter ℕ) (𝓝 z)):
      ∀ᶠ i in (l:Filter ℕ),prop i (q i):=by
    have zl:z∈L:=by
      by_contra miss
      obtain ⟨V,nb,ev⟩:=outside z miss
      have inV:∀ᶠ i in (l:Filter ℕ),Y i (q i)∈V:=lim nb
      obtain ⟨i,inside,none⟩:=(inV.and (ev.filter_mono finer)).exists
      exact none (q i) inside
    obtain ⟨hz,sign⟩:=local_affine_planarity_of_actual_support_at_a_nonzero_point_excludes_singularity_and_fixes_its_normal s sh A blow outside zl (away z zk) un (op.mem_nhds (ku zk)) planar
    obtain ⟨σ,sg,nlim⟩:=regular_seq_unit_normal_tendsto unit orth A finer reg hits outside hz lim
    let m:=euclideanUnitChartNormal (A.patches z hz).position 0
    change n=m ∨ n= -m at sign
    change Tendsto (fun i=>N (X (q i))) (l:Filter ℕ) (𝓝 (σ • m)) at nlim
    have orient:σ • m=n ∨ σ • m= -n:=by
      rcases sg with h|h <;> rcases sign with e|e <;> simp [h,e]
    rcases orient with h|h
    · rw [h] at nlim
      filter_upwards [nlim (ball_mem_nhds n rp)] with i close
      exact (min_le_left _ _).trans_lt (by simpa only [mem_preimage,mem_ball,dist_eq_norm] using close)
    · rw [h] at nlim
      filter_upwards [nlim (ball_mem_nhds (-n) rp)] with i close
      exact (min_le_right _ _).trans_lt (by simpa only [mem_preimage,mem_ball,dist_eq_norm,sub_neg_eq_add] using close)
  obtain ⟨b,bp,ev⟩:=uniform_neighborhood_of_converging_seeds l finer Y prop ck seq
  filter_upwards [ev] with i good
  intro g cg inK
  let W:=range g
  have rank:1<Module.rank ℝ ℂ:=by rw [←Module.finrank_eq_rank,Complex.finrank_real_complex];norm_num
  let _ : PreconnectedSpace (sphere (0:ℂ) 1):=isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere rank (0:ℂ) 1)
  have conn:IsPreconnected W:=isPreconnected_range cg
  have ctl(q:s.carrier)(mem:q∈W):coreNormalDistance (N (X q)) n<r:=by
    obtain ⟨z,rfl⟩:=mem
    exact good (Y i (g z)) (inK z) (g z) (by simpa using bp)
  let z0:sphere (0:ℂ) 1:=⟨1,by simp⟩
  have m0:g z0∈W:=mem_range_self _
  rcases min_lt_iff.mp (ctl (g z0) m0) with h|h
  · left
    have anchor:dist (N (X (g z0))) n<r:=by rw [dist_eq_norm];exact h
    have stay:=preconnected_oriented_normal_choice conn nc un (min_le_right ε 1) ctl m0 anchor
    exact fun z=>(stay (g z) (mem_range_self z)).trans_le (min_le_left ε 1)
  · right
    have anchor:dist (N (X (g z0))) (-n)<r:=by rw [dist_eq_norm,sub_neg_eq_add];exact h
    have stay:=preconnected_oriented_normal_choice conn nc (by simpa only [norm_neg] using un : ‖-n‖=1) (min_le_right ε 1)
      (fun q hq=>by rw [core_normal_distance_neg_right];exact ctl q hq) m0 anchor
    exact fun z=>(stay (g z) (mem_range_self z)).trans_le (min_le_left ε 1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_connected_material_circle_in_a_planar_blowdown_shell_has_one_uniform_signed_original_normal
