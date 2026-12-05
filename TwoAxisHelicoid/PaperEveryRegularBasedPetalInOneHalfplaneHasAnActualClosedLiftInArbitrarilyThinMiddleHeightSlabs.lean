import TwoAxisHelicoid.PaperEveryBasedRegularProjectedLoopOnAnActualFlatPlaneHasTwoOppositeMaterialReturns
import TwoAxisHelicoid.PaperEitherSignedCartesianTransverseCoordinateIsAnActualSurfaceChartOnTheRegularAxisPlane
import TwoAxisHelicoid.PaperEveryNonzeroCoplanarSingularityHasAnActualRegularTangentPetalOnOneSignedOriginalAxis
import TwoAxisHelicoid.PaperOppositeReflectedReturnsOfTwoActualMaterialPathsInOneOpenHalfplaneMustLandOnTheStartingAxis
import TwoAxisHelicoid.PaperEveryActualLiftOfAnOffOriginProjectionCircleEventuallyAvoidsEachCompactMaterialCore
import TwoAxisHelicoid.PaperEachPointOfEitherActualAxisHasAReflectionSymmetricMaterialHeightFiberAtEveryScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- An actual one-sided petal in the regular central plane, with its base
on a genuine axis, always has a closed original lift in any prescribed
thin height slab, eventually on the original extraction. -/
theorem every_regular_one_sided_petal_based_on_a_true_axis_has_an_original_closed_lift_in_each_positive_height_slab
    (s : PaperSurface) {N : E3 → E3} (normal : IsGeometricUnitNormalField s.image N)
    {T : ChartedSpace ℂ s.image} (hT : IsComplexStructureOf s.image N T)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop) (sh : Tendsto a atTop (𝓝 0))
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ i in atTop, ∀ p : s.carrier,
      a i • coordinateToEuclidean (s.position p) ∈ V →
      surfaceCurvatureScale (fun q => a i • s.position q) p ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ i in atTop, ∃ p : s.carrier,
      a i • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ p : s.carrier,
      a i • coordinateToEuclidean (s.position p) ∉ V)
    (flat : IsFlatBlowdownPlane A e2 0)
    (j : Fin 3) (axis : j=0 ∨ j=2) (b : ℝ) (bn : b≠0) (γ : C(unitInterval,ℂ)) (loop : γ 1=γ 0)
    (base : trueTwoAxisPlanePoint (γ 0) j=0)
    (plane : ∀ t, inner ℝ (trueTwoAxisPlanePoint (γ t)) e2=0 ∧ trueTwoAxisPlanePoint (γ t) ∉ S)
    {d : ℝ} (dp : 0<d) (away : ∀ t, d≤‖γ t‖)
    (upper : ∀ t∈Ioo (0:unitInterval) 1, 0<b*trueTwoAxisPlanePoint (γ t) j)
    {ε : ℝ} (ep : 0<ε) :
    let Z := fun i (p : s.carrier) => a i • coordinateToEuclidean (s.position p)
    ∀ᶠ i in (l : Filter ℕ), ∃ G : C(unitInterval,s.carrier), G 1=G 0 ∧
      ∀ t, physicalTwoAxisAmbientProjection (Z i (G t))=γ t ∧ |Z i (G t) 1|<ε := by
  intro Z
  let X := trueTwoAxisPlanePoint
  obtain ⟨K,ck,cut⟩ := two_actual_material_paths_entering_one_open_halfplane_and_returning_to_a_reflected_pair_have_zero_return_heights
    s normal hT horizontal vertical
  have esc := all_scaled_two_axis_projections_of_a_fixed_compact_original_core_shrink_to_zero s ck (sh.mono_left finer) dp
  have lifts := forward_and_backward_true_material_lifts_of_a_regular_plane_loop_have_opposite_return_heights s normal finer A
    regular hits outside flat X the_zero_height_two_axis_plane_is_smooth γ loop plane ep
  have ax : X (γ 0) 0=0 ∨ X (γ 0) 2=0 := by rcases axis with rfl|rfl; exact Or.inl base;exact Or.inr base
  have jz : e2 j=0 := by rcases axis with rfl|rfl <;> rfl
  have e20 : e2 0=0 := rfl
  have e22 : e2 2=0 := rfl
  have e21 : e2 1=1 := rfl
  have Qe : physicalTwoAxisAmbientProjection e2=0 := by apply Complex.ext <;> rfl
  filter_upwards [lifts,esc] with i lift escape
  have ap := A.positive i
  obtain ⟨⟨p,start⟩,symmetry⟩ := every_point_of_a_true_axis_has_a_scaled_material_seed_and_a_reflection_symmetric_perpendicular_fiber
    s horizontal vertical ap (X (γ 0)) rfl ax
  obtain ⟨G,F,u,w,g0,f0,u0,_,opp,angle,info⟩ := lift p start symmetry
  have project {q : s.carrier} {z : ℂ} {h : ℝ} (eq : Z i q=X z+h • e2) :
      physicalTwoAxisAmbientProjection (Z i q)=z := by
    rw [eq,map_add,map_smul,Qe,smul_zero,add_zero]; exact physical_projection_from_the_zero_height_plane _
  have coord {q : s.carrier} {z : ℂ} {h : ℝ} (eq : Z i q=X z+h • e2) (n : Fin 3) :
      a i*(s.position q) n=X z n+h*e2 n := congrArg (fun v : E3 => v n) eq
  have height {q : s.carrier} {z : ℂ} {h : ℝ} (eq : Z i q=X z+h • e2) :
      a i*(s.position q) 1=h := by simpa only [show X z 1=0 from rfl,e21,mul_one,zero_add] using coord eq 1
  have gu (t : unitInterval) := (info t).2.2.1
  have fu (t : unitInterval) := (info t).2.2.2
  have escG (t : unitInterval) : G t ∉ K := escape _ ((project (gu t)).symm ▸ away t)
  have escF (t : unitInterval) : F t ∉ K := escape _ ((project (fu t)).symm ▸ away (unitInterval.symm t))
  have coeff {q : s.carrier} {z : ℂ} {h : ℝ} (eq : Z i q=X z+h • e2) {n : Fin 3} (hn : e2 n=0) :
      a i*(s.position q) n=X z n := by simpa only [hn,mul_zero,add_zero] using coord eq n
  have signG (t : unitInterval) (ht : t ∈ Ioo (0:unitInterval) 1) :
      0<(b*a i)*(s.position (G t)) j := by rw [mul_assoc,coeff (gu t) jz]; exact upper t ht
  have signF (t : unitInterval) (ht : t ∈ Ioo (0:unitInterval) 1) :
      0<(b*a i)*(s.position (F t)) j := by
    rw [mul_assoc,coeff (fu t) jz]
    apply upper
    constructor <;> change _ < (_:ℝ)
    · change 0<1-(t:ℝ)
      exact sub_pos.mpr ht.2
    · change 1-(t:ℝ)<1
      exact sub_lt_self _ ht.1
  obtain ⟨chart,src,pro⟩ := either_signed_coordinate_in_the_axes_plane_is_the_imaginary_part_of_a_material_chart
    s normal p angle j axis (b*a i) (mul_ne_zero bn ap.ne')
  have gj : (s.position (G 1)) j=0 := by
    have eq := coeff (gu 1) jz
    rw [loop,base] at eq
    exact (mul_eq_zero.mp eq).resolve_left ap.ne'
  have both (n : Fin 3) (hn : e2 n=0) : (s.position (F 1)) n=(s.position (G 1)) n := by
    apply mul_left_cancel₀ ap.ne'
    rw [coeff (gu 1) hn,coeff (fu 1) hn,unitInterval.symm_one,loop]
  have neg : (s.position (F 1)) 1= -(s.position (G 1)) 1 := by
    apply mul_left_cancel₀ ap.ne'
    rw [mul_neg,height (gu 1),height (fu 1),opp,neg_neg]
  have closed := cut j axis (b*a i) G F escG escF (g0.trans f0.symm) signG signF chart (g0 ▸ src) pro gj (both 0 e20) (both 2 e22) neg
  have u1 : u 1=0 := (height (gu 1)).symm.trans (by rw [closed.1,mul_zero])
  have mat : Z i (G 1)=Z i (G 0) := by
    dsimp only [Z]; rw [gu 1,gu 0,loop,u1,u0]
  have same : coordinateToEuclidean (s.position (G 1)) = coordinateToEuclidean (s.position (G 0)) :=
    (Homeomorph.smulOfNeZero (a i) ap.ne' : E3 ≃ₜ E3).injective mat
  refine ⟨G,s.closedEmbedding.injective (congrArg WithLp.ofLp same),?_⟩
  intro t
  exact ⟨project (gu t),by change |a i*(s.position (G t)) 1|<ε;rw [height (gu t)];exact (info t).1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_regular_one_sided_petal_based_on_a_true_axis_has_an_original_closed_lift_in_each_positive_height_slab
