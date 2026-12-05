import TwoAxisHelicoid.PaperEveryNonzeroSingularityForcesPhysicalAreaConcentration
import TwoAxisHelicoid.PaperRawTwoAxisUnboundedCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter MeasureTheory Manifold Metric Topology InnerProductSpace Matrix
open scoped Manifold Topology ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure

/-- One true nonzero curvature singularity on one sequence supplies
arbitrarily large normalized areas on finite balls of the original surface. -/
theorem PaperSurface.one_nonzero_curvature_blowup_forces_unbounded_original_ball_area_ratios (s:PaperSurface)
    {a:ℕ→ℝ}(pos:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0)){x:E3}(nz:x≠0)
    (blow:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun p=>a i • s.position p) q):
    let X:=coordinateToEuclidean ∘ s.position
    let μ:=s.physicalRiemannianArea
    ∀C:ℝ,∃r:ℝ,0<r ∧ C*r^2<μ.real (X ⁻¹' ball 0 r):=by
  intro X μ C
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  let _:=s.physical_sigmaCompactSpace
  let _ : IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  let b:=‖x‖+1
  have bp:0<b:=by dsimp [b];positivity
  have near:ball (0:E3) b∈𝓝 x:=isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by dsimp [b];linarith))
  have conc:=raw_nonzero_curvature_blowup_forces_physical_area_concentration s a pos shr nz blow
  have large:=conc (ball 0 b) near
  obtain ⟨i,hi⟩:=(large.eventually (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r:=C*b^2)))).exists
  let r:=b/a i
  have rp:0<r:=div_pos bp (pos i)
  let P:=X ⁻¹' ball 0 r
  have eq:(fun q:s.carrier=>a i • coordinateToEuclidean (s.position q)) ⁻¹' ball 0 b=P:=by
    ext p
    change a i • X p∈ball 0 b ↔ X p∈ball 0 (b/a i)
    rw [mem_ball_zero_iff,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (pos i).le,lt_div_iff₀ (pos i),mul_comm]
  have prop:IsProperMap X:=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  have finite:μ P<⊤:=(measure_mono (preimage_mono ball_subset_closedBall)).trans_lt (prop.isCompact_preimage (isCompact_closedBall 0 r)).measure_lt_top
  change ENNReal.ofReal (C*b^2)<(ENNReal.ofReal (a i))^2*μ ((fun q:s.carrier=>a i • coordinateToEuclidean (s.position q)) ⁻¹' ball 0 b) at hi
  have mass:μ P=ENNReal.ofReal (μ.real P):=(ENNReal.ofReal_toReal finite.ne).symm
  rw [eq,mass,←ENNReal.ofReal_pow (pos i).le,←ENNReal.ofReal_mul (sq_nonneg _)] at hi
  refine ⟨r,rp,?_⟩
  change C*(b/a i)^2<μ.real P
  have cut:=lt_of_not_ge (fun bad: (a i)^2*μ.real P≤C*b^2=>hi.not_ge (ENNReal.ofReal_le_ofReal bad))
  rw [div_pow,←mul_div_assoc,div_lt_iff₀ (sq_pos_of_pos (pos i))]
  linarith only [cut]

/-- The two original contained axes supply the required physical singularity. -/
theorem original_two_axis_ball_area_ratios_are_unbounded
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    let X:=coordinateToEuclidean ∘ s.position
    ∀C:ℝ,∃r:ℝ,0<r ∧ C*r^2<s.physicalRiemannianArea.real (X ⁻¹' ball 0 r):=by
  obtain ⟨a,_,_,_,pos,shr,_,_,_,_,_,blow,_,_,_,_,x,sx,norm⟩:=raw_two_axis_has_unit_singular_blowdown s horizontal vertical
  have nz:x≠0:=by intro hx;rw [hx,norm_zero] at norm;norm_num at norm
  exact s.one_nonzero_curvature_blowup_forces_unbounded_original_ball_area_ratios pos shr nz (blow x sx)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.one_nonzero_curvature_blowup_forces_unbounded_original_ball_area_ratios
#print axioms TwoAxisHelicoid.Paper.original_two_axis_ball_area_ratios_are_unbounded
