import TwoAxisHelicoid.PaperTheFlatMaterialHeightsJustInsideEitherRegularFaceHoldInEveryPrescribedGenuineNormalOrientation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Beyond a genuine central plane, if the positive open halfspace is
singularity-free, any nonflat supported height belongs to a single connected
leaf which stays strictly positive and meets every higher plane. -/
theorem on_a_singularity_free_side_each_nonflat_leaf_stays_above_the_central_plane_and_attains_every_higher_height
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(central:IsFlatBlowdownPlane A m 0)(below:∀w∈S,inner ℝ w m≤0)
    {x:E3}(xl:x∈L)(xp:0< inner ℝ x m)(gap:¬IsFlatBlowdownPlane A m (inner ℝ x m)):
    (∀z∈A.leaf x,0< inner ℝ z m) ∧ ∀t:ℝ,inner ℝ x m≤t→∃z∈A.leaf x,inner ℝ z m=t:=by
  let H:=fun z:E3=>inner ℝ z m
  have cont:Continuous H:=continuous_id.inner continuous_const
  have xr:x∈L\S:=⟨xl,fun xs=>xp.not_ge (below x xs)⟩
  have pc:=(A.leaf_isConnected x).isPreconnected
  have pos(z:E3)(zl:z∈A.leaf x):0<H z:=by
    by_contra! low
    obtain ⟨w,wl,atw⟩:=pc.intermediate_value zl (A.mem_leaf_self x) cont.continuousOn (show (0:ℝ)∈Icc (H z) (H x) from ⟨low,xp.le⟩)
    have wr:=A.leaf_subset_regular xr wl
    have eq:=(every_genuine_flat_level_of_any_unmarked_original_blowdown_is_the_closure_of_one_regular_punctured_plane s fine sh A blow reg hits off central wr atw).1
    have back:x∈A.leaf w:=Relation.EqvGen.symm _ _ wl
    rw [eq] at back
    exact xp.ne' back.1
  refine ⟨pos,?_⟩
  intro t xt
  by_contra no
  have bd(z:E3)(zl:z∈A.leaf x):H z≤t:=by
    by_contra! high
    exact no (pc.intermediate_value (A.mem_leaf_self x) zl cont.continuousOn (show t∈Icc (H x) (H z) from ⟨xt,high.le⟩))
  obtain ⟨n,base,faces⟩:=both_boundary_planes_of_every_bounded_height_nonflat_leaf_of_an_arbitrary_unmarked_original_blowdown_contain_genuine_curvature_singularities s fine sh A blow reg hits off
  rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh fine A blow reg hits off central base with same|opp
  · subst n
    obtain ⟨u,_,v,vs,_,_,str,_⟩:=faces x xr gap ⟨t,fun z hz=>by rw [abs_of_pos (pos z hz)];exact bd z hz⟩
    exact xp.not_ge (((str x (A.mem_leaf_self x)).2.le).trans (below v vs))
  · have sign(z:E3):inner ℝ z m= -inner ℝ z n:=by rw [opp,inner_neg_right]
    have gn:¬IsFlatBlowdownPlane A n (inner ℝ x n):=by
      intro fn
      apply gap
      rw [sign,opp]
      exact flat_plane_neg_normal A fn
    have bounded(z:E3)(zl:z∈A.leaf x):|inner ℝ z n|≤t:=by
      have eq:|inner ℝ z n|=inner ℝ z m:=by
        rw [sign,abs_of_nonpos (by have pp:=pos z zl;change 0< inner ℝ z m at pp;rw [sign] at pp;linarith)]
      rw [eq];exact bd z zl
    obtain ⟨u,us,v,_,_,_,str,_⟩:=faces x xr gn ⟨t,bounded⟩
    have lt:inner ℝ u n< inner ℝ x n:=(str x (A.mem_leaf_self x)).1
    have pu:=below u us
    rw [sign] at pu xp
    linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_singularity_free_side_each_nonflat_leaf_stays_above_the_central_plane_and_attains_every_higher_height
