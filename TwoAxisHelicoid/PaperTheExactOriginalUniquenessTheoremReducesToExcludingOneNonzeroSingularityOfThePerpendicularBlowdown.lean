import TwoAxisHelicoid.PaperAnOriginalTwoAxisSurfaceHasAnAsymptoticHelicoidOrTheSamePerpendicularCentralPlaneAtAllScales
import TwoAxisHelicoid.PaperArbitraryOrthogonalLinesGiveAnActualFramedRhombicPunctureWithNoEndHypothesis
import TwoAxisHelicoid.PaperAFlatLevelNormalToTheCommonPerpendicularForcesAllRawSingularitiesIntoTheCentralPlaneWithUniformPhysicalSeparation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Matrix InnerProductSpace Metric
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- With a common perpendicular normal at every scale, the two axes give
one actual blowdown with a nonzero singular point at unit distance in
the central plane and locally isolated from all other singular points. -/
theorem the_remaining_perpendicular_direction_supplies_a_unit_isolated_singularity_of_a_genuine_central_plane
    (s:PaperSurface)(hx:∀u:ℝ,(![u,0,0]:Fin 3→ℝ)∈range s.position)
    (hz:∀u:ℝ,(![0,0,u]:Fin 3→ℝ)∈range s.position)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (lim:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position)
      (N ∘ coordinateToEuclidean ∘ s.position) e2):
    ∃(a:ℕ→ℝ)(l:Ultrafilter ℕ)(S L:Set E3)(A:BlowdownRegularAtlas s a l S L),
      (l:Filter ℕ)≤atTop ∧ Tendsto a atTop (𝓝 0) ∧ (0:E3)∈S ∧
      (∀ x∈S,∀ V∈𝓝 x,∀ K:ℝ,∀ᶠ j in atTop,∃p:s.carrier,
        a j • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a j • s.position q) p) ∧
      (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
        surfaceCurvatureScale (fun q=>a j • s.position q) p≤B) ∧
      (∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V) ∧
      (∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) ∧
      IsFlatBlowdownPlane A e2 0 ∧ (∀z∈S,inner ℝ z e2=0) ∧
      (∃δ>0,∀z∈S,z≠0→∀w∈S,w≠z→δ*‖z‖≤dist w z) ∧ ∃z∈S,‖z‖=1:=by
  obtain ⟨a,S,L,l,_,sh,_,_,origin,_,finer,blow,reg,hits,outside,⟨A⟩,unitS⟩:=raw_two_axis_has_unit_singular_blowdown s hx hz
  have unit:‖e2‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [e2,norm_coord_sq];norm_num
  have dim:dimH S≤1:=(raw_blowdown_singular_projection_cover s a sh finer A blow reg hits outside).1
  obtain ⟨x,lev,free⟩:=physical_affine_plane_has_point_off_one_dimensional_set dim unit 0
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have fp:IsFlatBlowdownPlane A e2 0:=A.flat_plane_of_original_normal_approximations finer reg hits outside
    (N ∘ coordinateToEuclidean ∘ s.position) un orth unit ⟨x,free,(real_inner_comm _ _).trans lev⟩ (lim.on_filter A.positive (sh.mono_left finer))
  have cls:=a_third_axis_flat_normal_forces_all_original_blowdown_singularities_to_be_coplanar_and_uniformly_separated s hx hz sh finer A blow reg hits outside fp
  exact ⟨a,l,S,L,A,finer,sh,origin,blow,reg,hits,outside,fp,cls.1,cls.2,unitS⟩

/-- Literal unmarked Theorem 1.2 follows as soon as a unit singularity
of the central perpendicular plane on one genuine two-axis blowdown is
excluded. The contained-axis branches are discharged here. -/
theorem exact_theorem12_of_excluding_a_unit_singularity_on_a_genuine_perpendicular_flat_plane
    (exclude:∀(s:PaperSurface),
      (∀u:ℝ,(![u,0,0]:Fin 3→ℝ)∈range s.position)→(∀u:ℝ,(![0,0,u]:Fin 3→ℝ)∈range s.position)→
      ∀{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L),
      (l:Filter ℕ)≤atTop → Tendsto a atTop (𝓝 0) → (0:E3)∈S →
      (∀ x∈S,∀ V∈𝓝 x,∀ K:ℝ,∀ᶠ j in atTop,∃p:s.carrier,
        a j • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a j • s.position q) p) →
      (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
        surfaceCurvatureScale (fun q=>a j • s.position q) p≤B) →
      (∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V) →
      (∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) →
      IsFlatBlowdownPlane A e2 0 → (∀z∈S,inner ℝ z e2=0) →
      (∃δ>0,∀z∈S,z≠0→∀w∈S,w≠z→δ*‖z‖≤dist w z) → ∀z∈S,‖z‖≠1):Theorem12:=by
  have finish(s:PaperSurface)(lines:ContainsOrthogonalLines s.image):∃H,IsHelicoid H ∧ DistTendsToZero s.image H:=by
    obtain ⟨F,ax,az,_⟩:=the_original_orthogonal_lines_hypothesis_supplies_a_framed_holomorphic_puncture_and_actual_rhombic_marking s lines
    let t:=s.transport F
    have hx(u:ℝ):(![u,0,0]:Fin 3→ℝ)∈range t.position:=by
      obtain ⟨p,hp⟩:=ax ⟨u,rfl⟩
      exact ⟨p,congrArg WithLp.ofLp hp⟩
    have hz(u:ℝ):(![0,0,u]:Fin 3→ℝ)∈range t.position:=by
      obtain ⟨p,hp⟩:=az ⟨u,rfl⟩
      exact ⟨p,congrArg WithLp.ofLp hp⟩
    obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus t.image from ⟨t,rfl⟩)
    rcases two_actual_axes_force_an_asymptotic_helicoid_or_the_persistent_perpendicular_direction t hx hz normal with near|⟨lim,_⟩
    · exact a_true_helicoidal_distance_asymptote_descends_through_any_rigid_frame s F near
    · obtain ⟨a,l,S,L,A,finer,sh,org,blow,reg,hits,out,fp,cls,sep,z,sz,unit⟩:=the_remaining_perpendicular_direction_supplies_a_unit_isolated_singularity_of_a_genuine_central_plane t hx hz normal lim
      exact False.elim (exclude t hx hz A finer sh org blow reg hits out fp cls sep z sz unit)
  intro M₁ M₂ h₁ o₁ h₂ o₂
  obtain ⟨s₁,rfl⟩:=h₁
  obtain ⟨s₂,rfl⟩:=h₂
  exact theorem_1_2_given_asymptotic_helicoids s₁.image s₂.image ⟨s₁,rfl⟩ o₁ (finish s₁ o₁) ⟨s₂,rfl⟩ o₂ (finish s₂ o₂)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_remaining_perpendicular_direction_supplies_a_unit_isolated_singularity_of_a_genuine_central_plane
#print axioms TwoAxisHelicoid.Paper.exact_theorem12_of_excluding_a_unit_singularity_on_a_genuine_perpendicular_flat_plane
