import TwoAxisHelicoid.PaperSharpTailAngle
import TwoAxisHelicoid.PaperProposition44

/-! Full Definition-Lemma 4.2, with its literal extended distance
supremum and genuine principal-curvature supremum, for an arbitrary
properly embedded minimal surface. No genus or end assumption occurs. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
set_option maxHeartbeats 2600000

theorem paperTubeNormal_inner_sum (x : E3) (v : Fin 3 → ℝ) :
    ⟪helicoidNormal 1 (paperTubeProjection x),coordinateToEuclidean v⟫=
      ∑ i,helicoidNormalField (paperTubeCoordinates x) i*v i := by
  rw [← paperTubeNormal_eq_projection]
  simp only [paperTubeNormal,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
    dotProduct,coordinateToEuclidean_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem paper_tangent_tail_angle {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {X : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding X)
    (regular : ∀ q,RegularImmersionChart X (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (bounded : BddAbove (range (surfaceCurvatureScale X))) {R₀ : ℝ}
    (small : paperTailDistance X R₀ ≤ ENNReal.ofReal (1/4:ℝ))
    (q : M) (far : R₀+1 ≤ ‖coordinateToEuclidean (X q)‖) (v : ℂ) :
    let V:=coordinateToEuclidean (fderiv ℝ (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)
    |⟪helicoidNormal 1 (paperTubeProjection (coordinateToEuclidean (X q))),V⟫| ≤
      (3+paperCurvatureSup X/2)*Real.sqrt ((paperTailDistance X (‖coordinateToEuclidean (X q)‖-1)).toReal)*‖V‖ := by
  intro V
  let D:=coordinateToEuclidean.comp (fderiv ℝ (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q))
  let C:=(3+paperCurvatureSup X/2)*Real.sqrt ((paperTailDistance X (‖coordinateToEuclidean (X q)‖-1)).toReal)
  change |⟪helicoidNormal 1 (paperTubeProjection (coordinateToEuclidean (X q))),D v⟫| ≤ C*‖D v‖
  by_cases zero : D v=0
  · rw [zero,inner_zero_right,abs_zero,norm_zero,mul_zero]
  · let l:=‖D v‖
    have lp : 0<l:=norm_pos_iff.mpr zero
    have unit : ‖D (l⁻¹ • v)‖=1 := by
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos lp]
      exact inv_mul_cancel₀ lp.ne'
    have sq : (∑ i,(fderiv ℝ (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) (l⁻¹ • v) i)^2)=1 := by
      have h:=congrArg (fun x:ℝ=>x^2) unit
      rw [one_pow] at h
      exact (EuclideanSpace.real_norm_sq_eq _).symm.trans h
    have h:=paper_unit_tangent_tail_angle embedded regular minimal bounded small q far (l⁻¹ • v) sq
    change |∑ i,helicoidNormalField (paperTubeCoordinates (coordinateToEuclidean (X q))) i*
      (fderiv ℝ (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) (l⁻¹ • v)) i| ≤ C at h
    rw [← paperTubeNormal_inner_sum (coordinateToEuclidean (X q))] at h
    change |⟪helicoidNormal 1 (paperTubeProjection (coordinateToEuclidean (X q))),D (l⁻¹ • v)⟫| ≤ C at h
    rw [map_smul,real_inner_smul_right,abs_mul,abs_inv,abs_of_pos lp] at h
    have hm:=mul_le_mul_of_nonneg_left h lp.le
    rw [← mul_assoc,mul_inv_cancel₀ lp.ne',one_mul] at hm
    simpa only [mul_comm] using hm

theorem paper_definition_lemma_4_2 (s : ProperMinimalSurface)
    (bounded : BddAbove (range (surfaceCurvatureScale s.position))) :
    Antitone (paperTailDistance s.position) ∧
    ∀ R₀ : ℝ,0<R₀ → paperTailDistance s.position R₀ ≤ ENNReal.ofReal (1/4:ℝ) →
      (∀ q : s.carrier,R₀ ≤ ‖coordinateToEuclidean (s.position q)‖ →
        coordinateToEuclidean (s.position q)∈paperDistanceTube ∧
        |paperSignedDistance (coordinateToEuclidean (s.position q))|=
          infDist (coordinateToEuclidean (s.position q)) (helicoidSurface 1) ∧
        infDist (coordinateToEuclidean (s.position q)) (helicoidSurface 1) ≤
          (paperTailDistance s.position ‖coordinateToEuclidean (s.position q)‖).toReal) ∧
      ∀ q : s.carrier,R₀+1 ≤ ‖coordinateToEuclidean (s.position q)‖ →
        ∀ V∈chartEuclideanTangent s.position (chartAt ℂ q) ((chartAt ℂ q) q),
        |⟪helicoidNormal 1 (paperTubeProjection (coordinateToEuclidean (s.position q))),V⟫| ≤
          (3+paperCurvatureSup s.position/2)*Real.sqrt
            ((paperTailDistance s.position (‖coordinateToEuclidean (s.position q)‖-1)).toReal)*‖V‖ := by
  refine ⟨paperTailDistance_antitone s.position,?_⟩
  intro R₀ _ small
  refine ⟨fun q far=>paperTailDistance_signed small q far,?_⟩
  intro q far V hv
  obtain ⟨v,rfl⟩:=hv
  exact paper_tangent_tail_angle s.closedEmbedding
    (smooth_surface_regular_manifold_chart s.smooth s.immersion) s.minimal bounded small q far v

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_tangent_tail_angle
#print axioms TwoAxisHelicoid.Paper.paper_definition_lemma_4_2
