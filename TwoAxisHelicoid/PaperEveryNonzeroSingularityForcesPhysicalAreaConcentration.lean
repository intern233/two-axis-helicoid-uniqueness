import TwoAxisHelicoid.PaperOriginalSingularMultigraphAreaRatios
import TwoAxisHelicoid.PaperOriginalRescaledPhysicalAreaDensityBound
import TwoAxisHelicoid.PaperRawImageUnitNormal
import TwoAxisHelicoid.PaperGeometricInducedAtlas
import TwoAxisHelicoid.PaperPrescribedNoFillRoundCollar

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold

/-- Every nonzero point of curvature blowup has unbounded true
homothetically rescaled Riemannian area in each fixed spatial neighborhood.
This uses only the original embedded minimal punctured torus. -/
theorem raw_nonzero_curvature_blowup_forces_physical_area_concentration
    (s:PaperSurface) (a:ℕ→ℝ) (ap:∀i,0<a i) (shr:Tendsto a atTop (𝓝 0))
    {x:E3} (xn:x≠0)
    (blowup:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈V ∧ B<surfaceCurvatureScale (fun p=>a i • s.position p) q) :
    x∈areaConcentrationSet (s.rescaledPhysicalArea a) atTop := by
  let M:=s.image
  have hm:IsEmbeddedMinimalPuncturedTorus M:=⟨s,rfl⟩
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal hm
  obtain ⟨S,hS⟩:=geometric_unit_normal_has_induced_atlas hm normal
  let _:=S
  let _:=hS.1
  have ei:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=ei.isEmbedding.toHomeomorph
  obtain ⟨d,_,_,_,_,atlas,core,_,_,_⟩:=
    paper_punctured_torus_round_end_chart s.modelTorus (j.symm.trans s.topologicalType)
  intro U un
  obtain ⟨δ,dp,near⟩:=Metric.mem_nhds_iff.mp un
  let R:=min (δ/4) (‖x‖/4)
  have xp:=norm_pos_iff.mpr xn
  have rp:0<R:=lt_min (by positivity) (by positivity)
  have away:2*R<‖x‖:=by linarith [min_le_right (δ/4) (‖x‖/4)]
  have sub:closedBall x (2*R)⊆U:=(closedBall_subset_ball (by linarith [min_le_left (δ/4) (‖x‖/4)])).trans near
  obtain ⟨B,bp,ratio⟩:=original_rescaled_physical_area_ratio_bound_in_end_chart s (M:=M) rfl normal hS d atlas core a ap shr x rp away
  rw [ENNReal.tendsto_nhds_top_iff_nat]
  intro k
  let weight:=Real.log 2*(2*Real.pi)
  have pos:0<weight:=mul_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) Real.pi_pos)
  obtain ⟨n,hn⟩:=exists_nat_gt (36*B*(k:ℝ)/weight)
  let N:=n+1
  have bound:36*B*(k:ℝ)<weight*N:=by
    have lt:36*B*(k:ℝ)<(n:ℝ)*weight:=(div_lt_iff₀ pos).mp hn
    dsimp [N];push_cast;nlinarith only [lt,pos]
  obtain ⟨c,cp,small,many⟩:=raw_singular_points_have_large_fixed_ball_area_ratios s a ap shr xn blowup N (Nat.succ_pos n) R rp
  filter_upwards [ratio,many] with i hi mass
  by_contra no
  have outer:s.rescaledPhysicalArea a i (closedBall x (2*R))≤ENNReal.ofReal (k:ℝ):=by
    have mon:s.rescaledPhysicalArea a i (closedBall x (2*R)) ≤ s.rescaledPhysicalArea a i U:=
      mul_le_mul_of_nonneg_left (measure_mono (preimage_mono sub)) bot_le
    simpa only [ENNReal.ofReal_natCast] using mon.trans (le_of_not_gt no)
  have up:=hi (6*c) k (by positivity) small (Nat.cast_nonneg k) outer
  have nonneg:0≤B*(k:ℝ)*(6*c)^2:=by positivity
  have le: c^2*Real.log 2*(2*Real.pi*N)≤B*(k:ℝ)*(6*c)^2:=
    (ENNReal.ofReal_le_ofReal_iff nonneg).mp (mass.trans up)
  have contradiction:=mul_lt_mul_of_pos_right bound (sq_pos_of_pos cp)
  dsimp [weight] at contradiction
  nlinarith only [le,contradiction]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonzero_curvature_blowup_forces_physical_area_concentration
