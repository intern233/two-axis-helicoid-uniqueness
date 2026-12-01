import TwoAxisHelicoid.PaperCurvatureTailProfiles
import TwoAxisHelicoid.SharpMinimalSurfaceSegments
import TwoAxisHelicoid.ThinCurveAngle

/-! The exact 3+k/2 tail angle estimate, using actual projected
surface curves with the sharp acceleration bound. No geodesic or
curve-existence conclusion is made an extra surface hypothesis. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
set_option maxHeartbeats 2600000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

theorem paper_unit_tangent_tail_angle {X : M → Fin 3 → ℝ}
    (embedded : IsClosedEmbedding X)
    (regular : ∀ q,RegularImmersionChart X (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (bounded : BddAbove (range (surfaceCurvatureScale X))) {R₀ : ℝ}
    (small : paperTailDistance X R₀ ≤ ENNReal.ofReal (1/4:ℝ))
    (q : M) (far : R₀+1 ≤ ‖coordinateToEuclidean (X q)‖)
    (v : ℂ)
    (unit : (∑ i,(fderiv ℝ (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v i)^2)=1) :
    |∑ i,helicoidNormalField (coordinateToTube (X q)) i*
      (fderiv ℝ (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v i)| ≤
      (3+paperCurvatureSup X/2)*Real.sqrt ((paperTailDistance X (‖coordinateToEuclidean (X q)‖-1)).toReal) := by
  let B:=paperCurvatureSup X
  let ε:=(paperTailDistance X (‖coordinateToEuclidean (X q)‖-1)).toReal
  have Bpos : 0 ≤ B:=paperCurvatureSup_nonneg X bounded
  have near : R₀ ≤ ‖coordinateToEuclidean (X q)‖-1:=by linarith
  have smalltail:=paperTailDistance_small small near
  have εpos : 0 ≤ ε:=ENNReal.toReal_nonneg
  have εsmall : ε ≤ 1/4:=smalltail.2
  have hv : (∑ i,(tubeCartesian ((coordinateToTube.comp
      (fderiv ℝ (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q))) v) i)^2)=1 := by
    simpa only [ContinuousLinearMap.comp_apply,tubeCartesian_coordinateToTube] using unit
  obtain ⟨γ,w,a,start,wstart,dx,dw,speed,acc⟩:=
    minimal_surface_sharp_tangent_segments embedded regular minimal Bpos
      (paperCurvatureSup_bound X bounded) q v hv
  have stay (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖coordinateToEuclidean (X q)‖-1 ≤ ‖coordinateToEuclidean (X (γ t))‖ := by
    have travel:=tube_surface_unit_curve_travel start dx speed ht
    have triangle:=norm_sub_norm_le (coordinateToEuclidean (X q)) (coordinateToEuclidean (X (γ t)))
    rw [← dist_eq_norm,dist_comm] at triangle
    linarith [ht.2]
  have thin (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ((coordinateToTube ∘ X) ∘ γ) t∈helicoidTubeEquiv.target ∧
      |helicoidSignedDistance (((coordinateToTube ∘ X) ∘ γ) t)| ≤ ε := by
    have bound:=paperTailDistance_point_bound X smalltail.1 (γ t) (stay t ht)
    have tube : coordinateToEuclidean (X (γ t))∈paperDistanceTube:=
      lt_of_le_of_lt (bound.trans εsmall) (by norm_num)
    refine ⟨(paperTubeCoordinates_mem_target _).mpr tube,?_⟩
    change |paperSignedDistance (coordinateToEuclidean (X (γ t)))| ≤ ε
    rw [paperSignedDistance_abs tube]
    exact bound
  have acceleration (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      (∑ i,(tubeCartesian (a t) i)^2) ≤ B^2:=acc t ht (by simp)
  have zeroI : (0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,by norm_num⟩
  change |∑ i,helicoidNormalField (coordinateToTube (X q)) i*
      (fderiv ℝ (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v i)| ≤
    (3+B/2)*Real.sqrt ε
  by_cases εzero : ε=0
  · have constant (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
        helicoidSignedDistance (((coordinateToTube ∘ X) ∘ γ) t)=0 :=
      abs_nonpos_iff.mp (εzero ▸ (thin t ht).2)
    have hd:=helicoidSignedDistance_curve_hasDerivAt (dx 0 zeroI) (thin 0 zeroI).1
    have hc : HasDerivWithinAt
        (fun t=>helicoidSignedDistance (((coordinateToTube ∘ X) ∘ γ) t)) 0 (Icc (0:ℝ) 1) 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr constant (constant 0 zeroI)
    have ud:=uniqueDiffOn_Icc_zero_one 0 zeroI
    have eq:=(hd.hasDerivWithinAt.derivWithin ud).symm.trans (hc.derivWithin ud)
    have bound:=le_of_eq (congrArg abs eq)
    simpa only [Function.comp_apply,start,wstart,ContinuousLinearMap.comp_apply,
      tubeCartesian_coordinateToTube,εzero,Real.sqrt_zero,mul_zero,abs_zero] using bound
  · have ep : 0<ε:=lt_of_le_of_ne εpos (Ne.symm εzero)
    have root : Real.sqrt ε ≤ 1 := by nlinarith [Real.sq_sqrt εpos,Real.sqrt_nonneg ε]
    have sub : Icc (0:ℝ) (Real.sqrt ε) ⊆ Icc 0 1:=fun _ ht=>⟨ht.1,ht.2.trans root⟩
    have h:=helicoid_distance_thin_curve_sqrt_bound ep (by linarith : ε ≤ 1/2) Bpos
      (fun t ht=>dx t (sub ht)) (fun t ht=>dw t (sub ht))
      (fun t ht=>(thin t (sub ht)).1) (fun t ht=>(thin t (sub ht)).2)
      (fun t ht=>speed t (sub ht)) (fun t ht=>acceleration t (sub ht))
    simpa only [helicoidDistanceVelocity,Function.comp_apply,start,wstart,
      ContinuousLinearMap.comp_apply,tubeCartesian_coordinateToTube] using h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_unit_tangent_tail_angle
