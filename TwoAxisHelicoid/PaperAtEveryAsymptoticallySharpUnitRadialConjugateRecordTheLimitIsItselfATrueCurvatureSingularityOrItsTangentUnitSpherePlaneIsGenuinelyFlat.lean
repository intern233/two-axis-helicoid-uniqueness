import TwoAxisHelicoid.PaperEveryRegularLeafOfAnUnmarkedOriginalBlowdownHasARegularSpatialContactWithAnActualFlatPlaneAtMostAsFarFromTheCoreAsItsStartingHeight
import TwoAxisHelicoid.PaperEveryNonzeroNormalizedRadialCompanionGrowthRecordOnAnUnmarkedBlowdownForcesANonzeroCurvatureSingularityOrASecondGenuineParallelPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The marked point itself is either a genuine singularity or the
unit normal foot of a genuine flat plane tangent to the unit sphere.
The alternatives occur on the same sharp-record blowdown. -/
theorem the_marked_unit_point_of_every_sharp_radial_record_is_itself_a_curvature_singularity_or_the_foot_of_a_genuine_unit_sphere_tangent_plane
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}(central:IsFlatBlowdownPlane A n 0)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→RawSpatialCoordinates)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (m:E3)(F:s.carrier→ℝ){D:ℝ}(eq:∀p,D≤‖coordinateToEuclidean (s.position p)‖ → F p=inner ℝ m (coordinateToEuclidean (Y p)))
    {b:ℕ→ℝ}(fast:Tendsto b (l:Filter ℕ) (𝓝 0))
    {e:ℕ→ℝ}(slope:Tendsto e (l:Filter ℕ) (𝓝 1))
    (innerBound:∀i p,‖a i • coordinateToEuclidean (s.position p)‖≤1 →
      |b i*(a i*F p)|≤e i*(a i+‖a i • coordinateToEuclidean (s.position p)‖))
    {x:E3}(unitX:‖x‖=1)(q:ℕ→s.carrier)(cv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 x))
    (mark:Tendsto (fun i=>b i*(a i*F (q i))) (l:Filter ℕ) (𝓝 1)):
    x∈S ∨ (x=n ∨ x= -n) ∧ IsFlatBlowdownPlane A n (inner ℝ x n):=by
  by_cases xs:x∈S
  · exact Or.inl xs
  have supp:x∈L:=by
    by_contra miss
    obtain ⟨U,near,none⟩:=outside x miss
    obtain ⟨i,hit,avoid⟩:=((cv.eventually near).and (finer none)).exists
    exact avoid (q i) hit
  have xr:x∈L \ S:=⟨supp,xs⟩
  have origin:=the_origin_is_a_curvature_singularity_of_every_actual_shrinking_blowdown_of_every_unmarked_original_minimal_punctured_torus s A.positive sh regular
  let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  let W:=fun i (p:s.carrier)=>b i*(a i*F p)
  let M:Set E3:={v|∃p:ℕ→s.carrier,Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 v) ∧ Tendsto (fun i=>W i (p i)) (l:Filter ℕ) (𝓝 1)}
  have carry(y:E3)(yr:y∈L \ S)(ym:y∈M):closure (A.leaf y)⊆M:=
    all_clipped_faster_original_companion_labels_saturate_every_regular_leaf_closure s finer (sh.mono_left finer) fast A origin regular hits outside ck Y R law m F eq yr 1 ym
  obtain ⟨c,closer,fc,z,zr,zc,hit⟩:=every_regular_leaf_of_any_unmarked_original_blowdown_has_a_regular_spatial_contact_with_a_genuine_plane_at_most_as_far_from_the_core_as_its_starting_height s finer sh A blow regular hits outside central xr
  have zmark:z∈M:=carry x xr ⟨q,cv,mark⟩ hit
  have cl:closure (A.leaf z)={v:E3|inner ℝ v n=c}:=(every_genuine_flat_level_of_any_unmarked_original_blowdown_is_the_closure_of_one_regular_punctured_plane s finer sh A blow regular hits outside fc zr zc).2
  have foot:c • n∈closure (A.leaf z):=by
    rw [cl];change inner ℝ (c • n) n=c
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,central.1];ring
  have norm:‖c • n‖=|c|:=by rw [norm_smul,central.1,mul_one,Real.norm_eq_abs]
  have bound:1≤|c|:=by
    by_contra! less
    obtain ⟨p,cp,cw⟩:=carry z zr zmark foot
    have dist:Tendsto (fun i=>‖X i (p i)‖) (l:Filter ℕ) (𝓝 |c|):=norm ▸ cp.norm
    have high:Tendsto (fun i=>e i*(a i+‖X i (p i)‖)) (l:Filter ℕ) (𝓝 |c|):=by simpa only [zero_add,one_mul] using slope.mul ((sh.mono_left finer).add dist)
    have one:Tendsto (fun i=>|W i (p i)|) (l:Filter ℕ) (𝓝 1):=by simpa only [abs_one] using cw.abs
    apply less.not_ge (le_of_tendsto_of_tendsto one high ?_)
    filter_upwards [dist.eventually_lt_const less] with i small
    exact innerBound i (p i) small.le
  have cap:|inner ℝ x n|≤1:=by simpa only [unitX,central.1,one_mul] using abs_real_inner_le_norm x n
  have which:c=inner ℝ x n:=closer.resolve_left (fun bad=>(bound.trans_lt (bad.trans_le cap)).false)
  have eq:|inner ℝ x n|=1:=le_antisymm cap (which ▸ bound)
  refine Or.inr ⟨?_,which ▸ fc⟩
  rcases abs_eq (zero_le_one (α:=ℝ)) |>.mp eq with pos|neg
  · left
    have sq:‖x-n‖^2=0:=by rw [←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,unitX,central.1,real_inner_comm x n,pos];norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp sq))
  · right
    have sq:‖x+n‖^2=0:=by rw [←real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,unitX,central.1,real_inner_comm x n,neg];norm_num
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp sq))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_marked_unit_point_of_every_sharp_radial_record_is_itself_a_curvature_singularity_or_the_foot_of_a_genuine_unit_sphere_tangent_plane
