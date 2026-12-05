import TwoAxisHelicoid.PaperTwoLiftsEnteringTheSameOpenProjectedHalfplaneHaveTheSameOriginalEndSide
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ComplexConjugate

/-- The actual two contained lines have signed defining functions in a
common puncture neighborhood. On a transverse fiber based on its fixed
axis the corresponding physical half-turn negates the defining function. -/
theorem each_true_axis_has_a_signed_end_coordinate_exchanged_on_every_perpendicular_height_fiber
    (s : PaperSurface) {N : E3 → E3} (normal : IsGeometricUnitNormalField s.image N)
    {T : ChartedSpace ℂ s.image} (hT : IsComplexStructureOf s.image N T)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ) ∈ range s.position) :
    ∃ K : Set s.carrier, IsCompact K ∧ ∀ k : Fin 3, k=0 ∨ k=2 → ∃ H : s.carrier → ℝ,
      ContinuousOn H Kᶜ ∧ (∀ p ∉ K, H p=0 → (s.position p) 1=0 ∧ (s.position p) k=0) ∧
      ∀ p ∉ K, ∀ q, (s.position p) k=0 → (s.position q) 0=(s.position p) 0 →
        (s.position q) 2=(s.position p) 2 → (s.position q) 1= -(s.position p) 1 → H q= -H p := by
  let _ := T
  let X := coordinateToEuclidean ∘ s.position
  have emb : IsEmbedding X := surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j : s.carrier ≃ₜ s.image := emb.toHomeomorph
  have ax : x1Axis ⊆ s.image := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨p,eq⟩ := horizontal t
    exact ⟨p,congrArg coordinateToEuclidean eq⟩
  have az : x3Axis ⊆ s.image := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨p,eq⟩ := vertical t
    exact ⟨p,congrArg coordinateToEuclidean eq⟩
  obtain ⟨D,f,g,_,mf,mg,act⟩ := both_original_half_turns_act_by_the_two_exact_reflections_in_one_genuine_holomorphic_puncture_coordinate
    ⟨s,rfl⟩ normal hT ax az
  obtain ⟨B,cb,law⟩ := mem_cocompact.mp act
  let K := j ⁻¹' B
  have ck : IsCompact K := j.isCompact_preimage.mpr cb
  let Z := D.coord ∘ j
  have cz : ContinuousOn Z Kᶜ := fun p hp =>
    ((D.coord.continuousAt (law hp).1).comp j.continuous.continuousAt).continuousWithinAt
  have co (p : s.carrier) : WithLp.ofLp ((j p):E3) = s.position p := rfl
  refine ⟨K,ck,?_⟩
  rintro k (rfl|rfl)
  · refine ⟨fun p => (Z p).re,Complex.continuous_re.comp_continuousOn cz,?_,?_⟩
    · intro p hp zero
      have a := law hp
      have eq : g (j p) = j p := by
        apply D.coord.injOn a.2.2.1 a.1
        apply a.2.2.2.2.trans
        apply Complex.ext <;> simp [show (D.coord (j p)).re=0 from zero]
      have sym := mg (j p)
      rw [eq,co] at sym
      have h0 := congrFun sym 0
      have h1 := congrFun sym 1
      change (s.position p) 0 = -(s.position p) 0 at h0
      change (s.position p) 1 = -(s.position p) 1 at h1
      exact ⟨by linarith only [h1],by linarith only [h0]⟩
    · intro p hp q p0 q0 q2 q1
      have sq : s.position q=halfTurnZ (s.position p) := by
        funext i;fin_cases i
        · change (s.position q) 0 = -(s.position p) 0
          rw [q0,p0,neg_zero]
        · exact q1
        · exact q2
      have eq : j q = g (j p) := by
        apply Subtype.ext
        apply PiLp.ext
        exact congrFun (sq.trans (mg (j p)).symm)
      change (D.coord (j q)).re = -(D.coord (j p)).re
      rw [eq,(law hp).2.2.2.2]
      simp
  · refine ⟨fun p => (Z p).im,Complex.continuous_im.comp_continuousOn cz,?_,?_⟩
    · intro p hp zero
      have a := law hp
      have eq : f (j p) = j p := by
        apply D.coord.injOn a.2.1 a.1
        apply a.2.2.2.1.trans
        apply Complex.ext <;> simp [show (D.coord (j p)).im=0 from zero]
      have sym := mf (j p)
      rw [eq,co] at sym
      have h2 := congrFun sym 2
      have h1 := congrFun sym 1
      change (s.position p) 2 = -(s.position p) 2 at h2
      change (s.position p) 1 = -(s.position p) 1 at h1
      exact ⟨by linarith only [h1],by linarith only [h2]⟩
    · intro p hp q p2 q0 q2 q1
      have sq : s.position q=halfTurnX (s.position p) := by
        funext i;fin_cases i
        · exact q0
        · exact q1
        · change (s.position q) 2 = -(s.position p) 2
          rw [q2,p2,neg_zero]
      have eq : j q = f (j p) := by
        apply Subtype.ext
        apply PiLp.ext
        exact congrFun (sq.trans (mf (j p)).symm)
      change (D.coord (j q)).im = -(D.coord (j p)).im
      rw [eq,(law hp).2.2.2.1]
      simp

/-- Outside a single compact core of the actual punctured torus,
two material paths leaving one regular point into the same projected
open half-plane cannot end at two different points exchanged by its
true axial half-turn on a normal height fiber. -/
theorem two_actual_material_paths_entering_one_open_halfplane_and_returning_to_a_reflected_pair_have_zero_return_heights
    (s : PaperSurface) {N : E3 → E3} (normal : IsGeometricUnitNormalField s.image N)
    {T : ChartedSpace ℂ s.image} (hT : IsComplexStructureOf s.image N T)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ) ∈ range s.position) :
    ∃ K : Set s.carrier, IsCompact K ∧ ∀ k : Fin 3, k=0 ∨ k=2 → ∀ c : ℝ,
      ∀ (g f : C(unitInterval,s.carrier)), (∀ t, g t ∉ K) → (∀ t, f t ∉ K) → g 0=f 0 →
      (∀ t ∈ Ioo (0:unitInterval) 1, 0 < c*(s.position (g t)) k) →
      (∀ t ∈ Ioo (0:unitInterval) 1, 0 < c*(s.position (f t)) k) →
      ∀ e : OpenPartialHomeomorph s.carrier ℂ, g 0 ∈ e.source →
      (∀ q ∈ e.source, (e q).im=c*(s.position q) k) →
      (s.position (g 1)) k=0 → (s.position (f 1)) 0=(s.position (g 1)) 0 →
      (s.position (f 1)) 2=(s.position (g 1)) 2 →
      (s.position (f 1)) 1= -(s.position (g 1)) 1 →
      (s.position (g 1)) 1=0 ∧ (s.position (f 1)) 1=0 := by
  obtain ⟨K,ck,cut⟩ := each_true_axis_has_a_signed_end_coordinate_exchanged_on_every_perpendicular_height_fiber
    s normal hT horizontal vertical
  refine ⟨K,ck,?_⟩
  intro k axis c g f gu fu eq gp fp e es chart e0 same0 same2 neg
  obtain ⟨H,hc,zero,odd⟩ := cut k axis
  have sign := odd _ (gu 1) _ e0 same0 same2 neg
  suffices h : (s.position (g 1)) 1=0 by exact ⟨h,by rw [neg,h,neg_zero]⟩
  by_contra nonzero
  have gn : H (g 1) ≠ 0 := fun he => nonzero (zero _ (gu 1) he).1
  have fnz : H (f 1) ≠ 0 := by rw [sign];exact neg_ne_zero.mpr gn
  have out (p : s.carrier) (hp : p ∈ Kᶜ) (pos : 0 < c*(s.position p) k) : H p ≠ 0 := by
    intro he
    rw [(zero p hp he).2,mul_zero] at pos
    exact lt_irrefl _ pos
  have same := based_material_paths_entering_one_open_projected_halfplane_have_the_same_cut_sign
    ck.isClosed.isOpen_compl hc out (gu 0) e es chart rfl eq.symm gu fu gp fp gn fnz
  rw [sign] at same
  rcases lt_or_gt_of_ne gn with h | h
  · exact h.not_gt (same.mpr (neg_pos.mpr h))
  · exact (not_lt_of_ge (neg_nonpos.mpr h.le)) (same.mp h)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_true_axis_has_a_signed_end_coordinate_exchanged_on_every_perpendicular_height_fiber
#print axioms TwoAxisHelicoid.Paper.two_actual_material_paths_entering_one_open_halfplane_and_returning_to_a_reflected_pair_have_zero_return_heights
