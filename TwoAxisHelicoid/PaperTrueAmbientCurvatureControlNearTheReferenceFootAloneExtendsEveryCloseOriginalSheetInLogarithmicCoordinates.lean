import TwoAxisHelicoid.PStarSurfaceEP
import TwoAxisHelicoid.PaperRawNormalWithHarmonicAreaCharts
import TwoAxisHelicoid.PaperRawOriginalIntrinsicCurvatureControlTrapsEverySmallConnectedComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Manifold Bundle Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
/-- Only the original material in a proportional spatial neighborhood of the reference graph point needs a curvature estimate to continue a nearby sheet over its own logarithmic disk. -/
theorem curvature_control_in_a_proportional_ambient_window_of_each_reference_point_gives_logarithmic_continuation_of_every_close_original_material_sheet
    (s : PaperSurface) {C : ℝ} (c1 : 1 ≤ C) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ {U : Set ℂ} (_op : IsOpen U) {v : ℂ→ℝ}
    (_sm : ∀z∈U,ContDiffAt ℝ ∞ v z) {ψ : ℂ→s.carrier} {o : s.carrier} {E : (Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}
    (_ortho : ∀u w,E u ⬝ᵥ E w=u ⬝ᵥ w)
    (_sheet : ∀z∈U,E (s.position (ψ z)-s.position o)=logarithmicGraph v z)
    {z center : ℂ} (_same : Complex.exp z = Complex.exp center) (_hz : z∈U) (_slope : ‖utsMgSlope v z‖ ≤ 1/1000)
    (q : s.carrier) (_projX : E (s.position q-s.position o) 0=(Complex.exp center).re)
    (_projY : E (s.position q-s.position o) 1=(Complex.exp center).im),
    let ρ := Real.exp z.re
    let X := coordinateToEuclidean ∘ s.position
    (∀ b : s.carrier, dist (X b) (X (ψ z)) ≤ ρ/(1000*C) → surfaceCurvatureScale s.position b ≤ 4*C/ρ) → dist (X q) (X (ψ z)) ≤ η*ρ →
    ∃ (φ : ℂ→s.carrier) (u : ℂ→ℝ), φ center=q ∧ ContinuousOn φ (ball center δ) ∧
      (∀w∈ball center δ,E (s.position (φ w)-s.position o)=logarithmicGraph u w) ∧
      SublinearSepMinimalGraph u (ball center δ) ∧ (∀w∈ball center δ,‖utsMgSlope u w‖ ≤ 1/2) ∧
      (∀w∈ball center δ,riemannianEDistOf s.physicalInducedMetric q (φ w) ≤ ENNReal.ofReal (ρ/(10000*C))) := by
  have cp : 0 < C := zero_lt_one.trans_le c1
  let δ := 1/(1000000*C)
  let η := 1/(100000000*C)
  have δp : 0 < δ := by dsimp [δ];positivity
  have ηp : 0 < η := by dsimp [η];positivity
  refine ⟨δ,η,δp,ηp,?_⟩
  intro U op v sm ψ o E ortho sheet z center same hz slope q qx qy ρ X far near
  let r := ρ/(10000*C)
  let B := 4*C/ρ
  have ρp : 0 < ρ := Real.exp_pos _
  have rp : 0 < r := div_pos ρp (by positivity)
  have Bp : 0 < B := div_pos (by positivity) ρp
  have tiny : 1000*B*r ≤ 1 := by dsimp only [B,r];field_simp [cp.ne',ρp.ne'];nlinarith only [cp,ρp,mul_pos cp ρp]
  have rdef : 10000*C*r=ρ := by dsimp only [r];field_simp [cp.ne']
  have δdef : 1000000*C*δ=1 := by dsimp only [δ];field_simp [cp.ne']
  have ηdef : 100000000*C*η=1 := by dsimp only [η];field_simp [cp.ne']
  have rsmall : 10000*r ≤ ρ := by nlinarith only [rdef,mul_le_mul_of_nonneg_right c1 rp.le]
  have gap : η*ρ=r/10000 := by dsimp only [r,η];field_simp [cp.ne'];ring
  have room : 4*δ*ρ<r/2 := by rw [←rdef];nlinarith only [mul_pos rp δp,congrArg (fun k:ℝ=>k*r) δdef,rp]
  have δlimit : δ≤1/4 := by nlinarith only [δdef,mul_le_mul_of_nonneg_right c1 δp.le]
  let _ : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier := s.topologicalType.symm.pathConnectedSpace
  have isom (p:s.carrier)(u w:TangentSpace 𝓘(ℝ,ℂ) p) : ⟪mvfderiv 𝓘(ℝ,ℂ) X p u,mvfderiv 𝓘(ℝ,ℂ) X p w⟫_ℝ=s.physicalInducedMetric.inner p u w := rfl
  have localBound (p:s.carrier) (dp : dist (X p) (X (ψ z)) ≤ η*ρ) : ∀b,riemannianEDistOf s.physicalInducedMetric p b ≤ ENNReal.ofReal (4*r) → surfaceCurvatureScale s.position b ≤ B := by
    intro b hb
    have d := (isometric_immersion_edist_le_pullback s.physicalInducedMetric s.physical_position_smooth_immersion.1 (fun p v=>isom p v v) p b).trans hb
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff (by positivity)] at d
    change dist (X p) (X b) ≤ 4*r at d
    apply far b
    have tri := dist_triangle (X b) (X p) (X (ψ z))
    rw [dist_comm (X b) (X p)] at tri
    have scale : ρ/(1000*C)=10*r := by dsimp only [r];field_simp [cp.ne'];ring
    rw [scale]
    rw [gap] at dp
    linarith only [tri,dp,d,rp]
  obtain ⟨N,ct,unit,perp,_⟩:=s.raw_normal_with_physical_harmonic_parameters
  obtain ⟨σ,sign,axis⟩:=pstar_surface_log_graph_normal_close_of_slope s.closedEmbedding.isEmbedding s.regular_charts unit perp o ortho op hz sm sheet (by norm_num : 0 ≤ (1/1000:ℝ)) slope
  have man : IsClosed (range s.position) := s.closedEmbedding.isClosed_range
  have left := localBound (ψ z) (by rw [dist_self];positivity)
  have right := localBound q near
  have hgap : |E (s.position q-s.position (ψ z)) 2| ≤ r/10000 := by
    rw [←pstarFrameAxis_inner_eq E ortho]
    have lo := abs_real_inner_le_norm (coordinateToEuclidean (s.position q-s.position (ψ z))) (pstarFrameAxis E)
    rw [pstarFrameAxis_norm E ortho,mul_one,map_sub] at lo
    exact lo.trans (by simpa only [X,Function.comp_apply,dist_eq_norm,←gap] using near)
  have re : Real.exp center.re=ρ := by simpa only [Complex.norm_exp] using congrArg norm same.symm
  have ex := pstar_surface_ep_tilt_and_lift s.physicalInducedMetric s.closedEmbedding.isEmbedding s.smooth isom s.regular_charts s.minimal ct unit perp o (ψ z) q ortho Bp.le rp tiny left right (man.inter isClosed_closedBall) (man.inter isClosed_closedBall) (by linarith only [rp] : 8*r<9*r) sign (axis.trans (by norm_num)) ((congrFun (sheet z hz) 0).trans (congrArg Complex.re same)) ((congrFun (sheet z hz) 1).trans (congrArg Complex.im same)) qx qy hgap δp δlimit (by rw [re];exact room)
  exact ex
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.curvature_control_in_a_proportional_ambient_window_of_each_reference_point_gives_logarithmic_continuation_of_every_close_original_material_sheet
