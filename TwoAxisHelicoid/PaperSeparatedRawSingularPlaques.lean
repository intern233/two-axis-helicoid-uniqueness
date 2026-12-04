import TwoAxisHelicoid.PaperFilledLeafPlaqueNoncrossing
import TwoAxisHelicoid.PaperMovingPlaqueCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff

theorem raw_patch_in_graph_cylinder_sign_trichotomy
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {o:E3} {R:ℝ} (Q:RawSingularCenteredGraph A o R) {U:Set ℂ} (Z:RawLeafMinimalPatch A U) (op:IsOpen U)
    (conn:IsPreconnected U) (inside:∀ z∈U,Q.basePoint (coordinateToEuclidean (Z.toFun z))∈ball (0:ℂ) R) :
    let h:=fun z=>Q.heightGap (coordinateToEuclidean (Z.toFun z))
    (∀ z∈U,h z<0) ∨ (∀ z∈U,h z=0) ∨ (∀ z∈U,0<h z) := by
  let P:=Q.patch (le_refl R)
  let f:U→ℝ:=fun z=>Q.heightGap (coordinateToEuclidean (Z.toFun z.val))
  let _:=Subtype.preconnectedSpace conn
  have cz:ContinuousOn Z.toFun U:=fun z hz=>(Z.smoothAt z hz).continuousAt.continuousWithinAt
  have cf:Continuous f:=Q.heightGap_continuousOn.comp_continuous
    (coordinateToEuclidean.continuous.comp (continuousOn_iff_continuous_domRestrict.mp cz)) (fun z=>inside z.val z.property)
  have zero:IsOpen {z|f z=0}:=by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    let w:=Q.basePoint (coordinateToEuclidean (Z.toFun z.val))
    have wIn:w∈ball (0:ℂ) R:=inside _ z.property
    have meet:coordinateToEuclidean (P.toFun w)=coordinateToEuclidean (Z.toFun z.val):=Q.position_of_zero_gap hz
    have germ:= (raw_punctured_regular_minimal_disks_have_unique_physical_germ finer A regular
      Z.leafPoint_mem P.leafPoint_mem Z.toFun P.toFun rfl meet (Z.smoothAt _ z.property)
      (P.smoothAt _ wIn) (Z.immersive _ z.property) (P.immersive _ wIn)
      (Filter.eventually_of_mem (op.mem_nhds z.property) Z.minimal)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds wIn) P.minimal)
      (Z.punctured_at op z.property) (P.punctured_at isOpen_ball wIn)).2
    let V:Set (Fin 3→ℝ):={t|Q.heightGap (coordinateToEuclidean t)=0}
    have all:V∈Filter.map P.toFun (𝓝 w):=show ∀ᶠ t in 𝓝 w,Q.heightGap (coordinateToEuclidean (Q.position t))=0 from
      Eventually.of_forall Q.heightGap_on_plaque
    rw [←germ] at all
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds all
  rcases sign_trichotomy_of_locally_open_zeros f cf zero with neg|eq|pos
  · exact Or.inl (fun z h=>neg ⟨z,h⟩)
  · exact Or.inr (Or.inl (fun z h=>eq ⟨z,h⟩))
  · exact Or.inr (Or.inr (fun z h=>pos ⟨z,h⟩))

/-- The true spatial displacement of every centered singular graph is
bounded by a universal constant times parameter distance. -/
theorem physical_orthogonal_plaque_spatial_bound
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} {A:BlowdownRegularAtlas s a l S L} :
    ∃ K:ℝ,0<K ∧ ∀(o:E3) (r:ℝ) (P:RawSingularCenteredGraph A o r) (z:ℂ),
      z∈ball (0:ℂ) r → dist (coordinateToEuclidean (P.position z)) o≤K*‖z‖ := by
  obtain ⟨C,cp,bound⟩:=uniform_cartesian_orthogonal_bounds
  let K:=‖coordinateToEuclidean‖*C
  have kp:0≤K:=mul_nonneg (norm_nonneg _) cp.le
  refine ⟨K+1,by linarith,?_⟩
  intro o r P z h
  have rp:0<r:=lt_of_le_of_lt (dist_nonneg (x:=z) (y:=0)) h
  have h0:=mem_ball_self (x:=(0:ℂ)) rp
  have diff:=fun t (ht:t∈ball (0:ℂ) r)=>(P.graphData _ ht).1.differentiableAt (by simp)
  have v:‖P.height z‖≤‖z‖:=by
    have m:=(convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_fderiv_le diff (fun w hw=>P.slope w hw) h0 h
    rw [P.zero_height,sub_zero,sub_zero] at m
    exact m.trans (by nlinarith [norm_nonneg z])
  have vec:‖euclideanGraph P.height z‖≤‖z‖:=by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    fin_cases j
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
    · exact v
  have f:‖P.frame (euclideanGraph P.height z)‖≤C*‖z‖:=(P.frame.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul ((bound _ P.orthogonal).1) vec (norm_nonneg _) cp.le)
  have h':coordinateToEuclidean (P.position z)=coordinateToEuclidean (P.frame (euclideanGraph P.height z))+o:=map_add _ _ _
  rw [h',dist_eq_norm,add_sub_cancel_right]
  calc
    _ ≤ ‖coordinateToEuclidean‖*‖P.frame (euclideanGraph P.height z)‖:=coordinateToEuclidean.le_opNorm _
    _ ≤ ‖coordinateToEuclidean‖*(C*‖z‖):=mul_le_mul_of_nonneg_left f (norm_nonneg _)
    _ ≤ (K+1)*‖z‖:=by dsimp [K]; nlinarith only [norm_nonneg z]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_patch_in_graph_cylinder_sign_trichotomy
#print axioms TwoAxisHelicoid.Paper.physical_orthogonal_plaque_spatial_bound
