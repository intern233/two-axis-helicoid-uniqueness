import TwoAxisHelicoid.PaperRadialAndAngularArcsOfOneActualLogarithmicMinimalGraphHaveTrueIntrinsicDistanceCostsLinearInPhysicalRadiusAndPhysicalArclength
import TwoAxisHelicoid.PaperEveryLipschitzMaterialPathMeasuredWithPhysicalChordsBoundsTheExactDistanceInTheOriginalInducedRiemannianMetric
import TwoAxisHelicoid.PaperAnchoredMacroscopicMultigraphHasSharpSmallSlopeHeightAtEveryIntermediateRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
/-- From the original macroscopic core, pass to the marked inner circle, turn there,
and then move radially to the specified material point. This bounds its true
intrinsic distance while charging angular travel at the inner radius only. -/
theorem the_true_intrinsic_distance_from_the_original_center_to_every_point_of_its_anchored_multigraph_is_linear_in_radius_plus_the_cost_of_the_inner_turns
    (s:PaperSurface){q:s.carrier}{ℓ L σ b:ℝ}{n:ℕ}
    (G:OriginalAnchoredBlowupGraph (coordinateToEuclidean ∘ s.position) s.position q ℓ L n σ b)
    (lp:0<ℓ)(ltL:ℓ<L)(sn:0≤σ)(sh:σ≤1/2)
    {w:ℂ}(hw:w∈almostFlatLogRegion (ℓ/4) L G.α n)(rad:Real.log ℓ≤w.re):
    riemannianEDistOf s.physicalInducedMetric q (G.Ψ w)≤
      ENNReal.ofReal ((3+4*Real.pi*(n:ℝ))*ℓ + 2*Real.exp 1*(Real.exp w.re-ℓ)) := by
  let U:=almostFlatLogRegion (ℓ/4) L G.α n
  have mg : SublinearSepMinimalGraph G.u U := by
    refine ⟨G.graph.smooth,G.graph.minimal,fun z hz=>(G.graph.gradient z hz).trans ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ sn sh 2) (Real.exp_pos (2*z.re)).le]
  obtain ⟨radial,circular⟩:=radial_and_circular_travel_on_one_original_minimal_logarithmic_graph_have_linear_true_intrinsic_cost (isOpen_almostFlatLogRegion _ _ _ _) mg G.graph.orthogonal G.graph.graph
  obtain ⟨θ,start,finish,path⟩:=G.inner_anchor
  let z₀:ℂ:=⟨Real.log ℓ,θ⟩
  let z₁:ℂ:=⟨Real.log ℓ,w.im⟩
  have eq : (Real.log ℓ:ℂ)+(θ:ℂ)*I=z₀ := by apply Complex.ext <;> simp [z₀]
  have first:=the_full_induced_riemannian_distance_is_bounded_by_the_actual_speed_of_every_material_lipschitz_path s path
  rw [eq] at first
  have left : Real.log (ℓ/4)<Real.log ℓ := Real.log_lt_log (by positivity) (by linarith only [lp])
  have right : Real.log ℓ<Real.log L := Real.log_lt_log lp ltL
  have arc (a b:ℝ)(ab:a≤b)(ha:G.α<a)(hb:b<G.α+2*Real.pi*(n:ℝ)):
      riemannianEDistOf s.physicalInducedMetric (G.Ψ ⟨Real.log ℓ,a⟩) (G.Ψ ⟨Real.log ℓ,b⟩)≤
        ENNReal.ofReal (4*Real.pi*(n:ℝ)*ℓ) := by
    have walk:=circular (Real.log ℓ) a b ab fun t ht=>⟨left,right,ha.trans_le ht.1,ht.2.trans_lt hb⟩
    rw [Real.exp_log lp] at walk
    apply walk.trans (ENNReal.ofReal_le_ofReal ?_)
    have width: b-a≤2*Real.pi*(n:ℝ) := by linarith only [ha,hb]
    nlinarith only [mul_le_mul_of_nonneg_left width lp.le]
  have between : riemannianEDistOf s.physicalInducedMetric (G.Ψ z₀) (G.Ψ z₁)≤
      ENNReal.ofReal (4*Real.pi*(n:ℝ)*ℓ) := by
    rcases le_total θ w.im with same|flip
    · exact arc _ _ same start hw.2.2.2
    · rw [riemannianEDistOf_comm]
      exact arc _ _ flip hw.2.2.1 finish
  have ray:=radial (Real.log ℓ) w.re w.im rad (fun x hx=>⟨left.trans_le hx.1,hx.2.trans_lt hw.2.1,hw.2.2⟩)
  rw [Real.exp_log lp] at ray
  change riemannianEDistOf _ (G.Ψ z₁) (G.Ψ w)≤_ at ray
  have rpos:0≤Real.exp w.re-ℓ := sub_nonneg.mpr ((Real.exp_log lp).symm.trans_le (Real.exp_le_exp.mpr rad))
  have h1:=((riemannianEDistOf_triangle s.physicalInducedMetric q (G.Ψ z₀) (G.Ψ z₁)).trans (add_le_add first between))
  refine (riemannianEDistOf_triangle s.physicalInducedMetric q (G.Ψ z₁) (G.Ψ w)).trans ((add_le_add h1 ray).trans ?_)
  rw [←ENNReal.ofReal_add (by positivity : 0≤3*ℓ) (by positivity : 0≤4*Real.pi*(n:ℝ)*ℓ),←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_intrinsic_distance_from_the_original_center_to_every_point_of_its_anchored_multigraph_is_linear_in_radius_plus_the_cost_of_the_inner_turns
