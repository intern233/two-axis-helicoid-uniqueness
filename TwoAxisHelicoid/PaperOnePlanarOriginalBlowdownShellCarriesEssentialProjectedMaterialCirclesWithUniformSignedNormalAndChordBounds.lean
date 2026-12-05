import TwoAxisHelicoid.PaperEachSufficientlyHighTransverseFlatOriginalRingContainsAnExactProjectedMaterialCircleSurroundingTheActualPuncture
import TwoAxisHelicoid.PaperTheSameTransverseOriginalMaterialCircleConnectsEveryPairByAPhysicalArcOfLengthAtMostEightTimesItsProjectedChord
import TwoAxisHelicoid.PaperAllOriginalMaterialCirclesInALocallyPlanarBlowdownShellHaveUniformTrueNormalsNearOneSignedPole
import TwoAxisHelicoid.PaperAnOriginalPlanarBlowdownForcesUniformHorizontalMaterialAndNormalControlThroughoutEveryFixedPuncturedShell
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology NNReal ENNReal RealInnerProductSpace unitInterval

/-- A single material section of an exact transverse projection circle at
scale a, recording its disk in the specified puncture coordinate and the
genuine signed normal estimate on this same parametrized curve. -/
structure EnclosingProjectedMaterialCircle (s:PaperSurface) {M:Type*}[TopologicalSpace M]
    (j:s.carrier≃ₜM)(E:PuncturedComplexEnd M)(N:E3→E3)(a:ℝ){n:E3}
    (un:‖n‖=1)(pole:E3)(ε:ℝ) where
  lift:sphere (0:ℂ) 1→s.carrier
  embedding:IsEmbedding lift
  disk:ℂ≃ₜℂ
  encloses:(0:ℂ)∈disk '' ball 0 1
  small:disk '' closedBall 0 1⊆ball 0 ε
  source:∀z,j (lift z)∈E.coord.source
  boundary:∀z,E.coord (j (lift z))=disk z
  projection:∀z:sphere (0:ℂ) 1,concentrationPlaneProjection un (a • coordinateToEuclidean (s.position (lift z)))=z
  shell:∀z,1≤‖a • coordinateToEuclidean (s.position (lift z))‖ ∧ ‖a • coordinateToEuclidean (s.position (lift z))‖≤2
  height:∀z,|inner ℝ (a • coordinateToEuclidean (s.position (lift z))) n|<ε
  normal:∀z,dist (N (coordinateToEuclidean (s.position (lift z)))) pole<ε
  transverse:∀z,1/2≤|inner ℝ n (N (coordinateToEuclidean (s.position (lift z))))|
  turn:let Y:=fun t:unitInterval=>a • coordinateToEuclidean (s.position (lift (complexCircleTraversal (t:ℝ))))
       LipschitzWith 32 Y ∧ eVariationOn Y univ≤(32:ℝ≥0∞)
  shortArc:∀z w:sphere (0:ℂ) 1,∃β:C(unitInterval,sphere (0:ℂ) 1),β 0=z ∧ β 1=w ∧
    let Y:=fun t:unitInterval=>a • coordinateToEuclidean (s.position (lift (β t)))
    LipschitzWith (8*nndist z w) Y ∧ eVariationOn Y univ≤((8*nndist z w:ℝ≥0):ℝ≥0∞)

/-- On one genuine planar blowdown shell, at each sufficiently late
ultrafilter index the same essential degree-one projected circle has one
signed pole and uniform short-arc bounds between any prescribed pair. -/
theorem one_planar_original_blowdown_shell_eventually_supplies_an_enclosing_projected_circle_with_one_uniform_signed_pole
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {M:Type*}[TopologicalSpace M](j:s.carrier≃ₜM)(E:PuncturedComplexEnd M)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}(un:‖n‖=1)(plane:∀x∈L,1/3<‖x‖→‖x‖<3→inner ℝ x n=0)
    {ε:ℝ}(ep:0<ε):
    ∀ᶠ i in (l:Filter ℕ),Nonempty (EnclosingProjectedMaterialCircle s j E N (a i) un n ε) ∨
      Nonempty (EnclosingProjectedMaterialCircle s j E N (a i) un (-n) ε):=by
  let X:=coordinateToEuclidean ∘ s.position
  let K:Set E3:={x|1/2≤‖x‖ ∧ ‖x‖≤2}
  let U:Set E3:={x|1/3<‖x‖ ∧ ‖x‖<3}
  have op:IsOpen U:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have ck:IsCompact K:=(isCompact_closedBall (0:E3) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun x (h:x∈K)=>mem_closedBall_zero_iff.mpr h.2)
  have sub:K⊆U:=fun _ h=>⟨by linarith [h.1],by linarith [h.2]⟩
  have avoid(x:E3)(h:x∈K):x≠0:=by
    intro eq
    have low:=h.1
    rw [eq,norm_zero] at low
    norm_num at low
  have localPlane(x:E3)(hx:x∈L)(xu:x∈U):inner ℝ x n=0:=plane x hx xu.1 xu.2
  obtain ⟨b,bp,row⟩:=a_sufficiently_high_transverse_flat_original_shell_has_one_exact_projected_material_circle_enclosing_the_actual_puncture s normal j E un ep
  have heights:=a_planar_original_blowdown_has_uniform_small_height_and_transverse_original_normals_on_every_compact_punctured_region s normal finer sh A blow reg hits outside un op localPlane ck sub avoid (lt_min ep (by norm_num:0<(1/8:ℝ)))
  have signed:=every_connected_material_circle_in_a_planar_blowdown_shell_has_one_uniform_signed_original_normal s normal finer sh A blow reg hits outside un op localPlane ck sub avoid ep
  filter_upwards [heights,signed,(sh.mono_left finer).eventually_lt_const bp] with i h sign ab
  obtain ⟨g,emb,F,owns,tiny,tag⟩:=row (a i) (A.positive i) ab (fun q lo hi=>⟨(h q ⟨lo,hi⟩).1.trans_le (min_le_right _ _),(h q ⟨lo,hi⟩).2⟩)
  have onK(z):a i • X (g z)∈K:=⟨le_trans (by norm_num) (tag z).2.2.2.2.1,(tag z).2.2.2.2.2⟩
  have proj(z):concentrationPlaneProjection un (a i • X (g z))=z:=(tag z).2.2.1
  have dot(z):1/2≤|inner ℝ n (N (X (g z)))|:=(h (g z) (onK z)).2.le
  have pack(m:E3)(cap:∀z,dist (N (X (g z))) m<ε):Nonempty (EnclosingProjectedMaterialCircle s j E N (a i) un m ε):=by
    refine ⟨⟨g,emb,F,owns,tiny,fun z=>(tag z).1,fun z=>(tag z).2.1,proj,fun z=>(tag z).2.2.2.2,?_,cap,dot,?_,?_⟩⟩
    · exact fun z=>(h (g z) (onK z)).1.trans_le (min_le_left _ _)
    · exact a_single_transverse_lift_of_the_unit_projection_circle_has_physical_speed_at_most_thirty_two s normal (A.positive i) un g emb.continuous proj dot
    · exact each_pair_on_one_transverse_material_circle_is_joined_on_that_circle_with_physical_speed_at_most_eight_times_its_chord s normal (A.positive i) un g emb.continuous proj dot
  exact (sign g emb.continuous onK).imp (pack n) (pack (-n))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_planar_original_blowdown_shell_eventually_supplies_an_enclosing_projected_circle_with_one_uniform_signed_pole
