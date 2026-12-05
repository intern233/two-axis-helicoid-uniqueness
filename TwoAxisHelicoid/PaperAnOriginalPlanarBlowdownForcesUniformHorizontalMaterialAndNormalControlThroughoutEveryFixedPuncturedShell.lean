import TwoAxisHelicoid.PaperAWholeOpenPortionOfAnUnmarkedBlowdownConfinedToAnAffinePlaneIsRegularAwayFromTheOriginAndHasThatPlaneNormal
import TwoAxisHelicoid.PaperUniformSeedNeighborhood
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- When a true blowdown lies in one central plane throughout an open region,
every material point in a compact subset off the origin has small height and a transverse normal
at the same indices. -/
theorem a_planar_original_blowdown_has_uniform_small_height_and_transverse_original_normals_on_every_compact_punctured_region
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
    ∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,a i • X q∈K→
      |inner ℝ (a i • X q) n|<ε ∧ 1/2< |inner ℝ n (N (X q))|:=by
  intro X
  let Y:=fun i (q:s.carrier)=>a i • X q
  let prop:=fun i q=>|inner ℝ (Y i q) n|<ε ∧ 1/2< |inner ℝ n (N (X q))|
  let _ : Nonempty s.carrier:=s.topologicalType.surjective.nonempty
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have one:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,un,one_pow]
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
    have eq:|inner ℝ n (σ • m)|=1:=by
      rcases orient with h|h
      · rw [h,one,abs_one]
      · rw [h,inner_neg_right,one,abs_neg,abs_one]
    have heights:=((lim.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=n))).abs)
    rw [planar z zl (ku zk),abs_zero] at heights
    have angles:=((tendsto_const_nhds (x:=n)).inner (𝕜:=ℝ) nlim).abs
    rw [eq] at angles
    exact (heights.eventually_lt_const ep).and (angles.eventually_const_lt (by norm_num))
  obtain ⟨b,bp,ev⟩:=uniform_neighborhood_of_converging_seeds l finer Y prop ck seq
  exact ev.mono fun i good q hq=>good (Y i q) hq q (by simpa using bp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_planar_original_blowdown_has_uniform_small_height_and_transverse_original_normals_on_every_compact_punctured_region
