import TwoAxisHelicoid.PaperOneShortMaterialPathConnectsTheSpecifiedOppositeSpiralSheetPointsOnTheSameInnerRayThroughTheirOwnCapturedCore
import TwoAxisHelicoid.PaperTheActualUnitNormalOfTheInterleavedSecondSpiralIsQuantitativelyCloseToOneFramePoleOnItsEntireCentralBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Matrix Topology Manifold ContDiff RealInnerProductSpace NNReal

/-- The central inverse-radius path between the two prescribed material
spirals sweeps every frame latitude up to a uniform quadratic slope
error. One of its two endpoints lies near each of the opposite poles. -/
theorem the_same_short_curve_between_the_two_actual_spiral_sheets_sweeps_all_frame_latitudes_up_to_the_quadratic_slope_error
    (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ:ℝ}{n:ℕ}
    (lp:0<ℓ)(room:6*ℓ≤L)(turns:24≤n)(sp:0<σ)(small:102400*σ≤1)
    (angular:2*Real.pi*(n:ℝ)*σ≤1/100)
    (P:OppositelyOrientedOriginalInterleavingSheets s ν a q ℓ L n σ)
    {φ:ℝ}(direction:P.first.α+Real.pi≤φ ∧ φ≤P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi)
    {cap:ℝ}(cp:0≤cap)(capture:∀w:s.carrier,dist (a • coordinateToEuclidean (s.position w)) (a • coordinateToEuclidean (s.position q))<8*ℓ →
      HasShortPhysicalPath (fun v=>a • coordinateToEuclidean (s.position v)) q w cap):
    let X:=fun v=>a • coordinateToEuclidean (s.position v)
    let F:=fun v=>ν (coordinateToEuclidean (s.position v))
    let A:=coordinateToEuclidean ∘ P.first.T.symm
    let m:=A ![0,0,1]
    let d:=A ![Real.cos φ,Real.sin φ,0]
    let z:ℂ:=(Real.log (2*ℓ):ℂ)+(φ:ℂ)*I
    let u:=P.first.Ψ z
    let c:=1-2*(102400*σ)^2
    ∃w:s.carrier,X u=X q+(2*ℓ) • d+P.first.u z • m ∧ X w=X q+(2*ℓ) • d+P.secondHeight (2*ℓ,φ) • m ∧
      inner ℝ (F u) m*inner ℝ (F w) m<0 ∧ c≤|inner ℝ (F u) m| ∧ c≤|inner ℝ (F w) m| ∧
      ∃γ:Path u w,∃k:ℝ≥0,(k:ℝ)=4*cap ∧ LipschitzWith k (X ∘ γ) ∧ q∈range γ ∧
      ∀y∈Icc (-c) c,∃t:unitInterval,inner ℝ (F (γ t)) m=y:=by
  intro X F A m d z u c
  obtain ⟨w,first,second,sign,γ,k,speed,lip,core,_⟩:=the_specified_primary_and_interleaved_sheet_points_on_one_inner_ray_are_joined_through_their_own_core_by_a_short_true_equator_crossing_path s normal ap lp room turns sp small angular P direction cp capture
  have n1:1≤n:=by omega
  have sec:c≤|inner ℝ (F w) m|:=the_measured_normal_of_the_interleaved_secondary_spiral_has_a_nearly_unit_absolute_vertical_component_throughout_its_actual_central_band s normal ap lp n1 sp small P le_rfl (by linarith only [room]) direction w second
  let G:=P.first
  have pp:0<Real.pi:=Real.pi_pos
  have wr:z∈almostFlatLogRegion (ℓ/4) L G.α n:=by
    have nm:((n-1:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast Nat.sub_le n 1
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [z,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
    · exact Real.log_lt_log (by positivity) (by linarith only [lp])
    · exact Real.log_lt_log (by positivity) (by linarith only [lp,room])
    · linarith only [direction.1,pp]
    · nlinarith only [direction.2,mul_le_mul_of_nonneg_left nm pp.le,pp]
  let v:=G.T (surfaceCartesianEquiv (F u))
  have horiz:v 0^2+v 1^2≤σ^2:=original_anchored_log_graph_normal_has_small_horizontal_part rfl normal ap G wr
  have nu:‖F u‖=1:=normal.unit _ ⟨u,rfl⟩
  have kn:‖coordinateToEuclidean v‖=1:=(orthogonal_coord_norm_eq G.graph.orthogonal _).trans ((congrArg norm (surfaceEuclidean_toCartesian _)).trans nu)
  have sq:=norm_coord_sq v
  rw [kn,one_pow] at sq
  have coord:inner ℝ (F u) m=v 2:=(each_original_material_polar_frame_has_unit_physical_directions_and_exact_radial_reconstruction G.T G.graph.orthogonal φ).2.2.2.1 _
  have mag:|v 2|≤1:=by rw [←sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow];nlinarith only [sq,sq_nonneg (v 0),sq_nonneg (v 1)]
  have pri:c≤|inner ℝ (F u) m|:=by
    rw [coord]
    dsimp [c]
    nlinarith only [horiz,sq,sq_abs (v 2),mul_nonneg (abs_nonneg (v 2)) (sub_nonneg.mpr mag),sq_nonneg σ]
  refine ⟨w,first,second,sign,pri,sec,γ,k,speed,lip,core,?_⟩
  intro y hy
  let f:=fun v=>inner ℝ (F v) m
  have nf:Continuous F:=normal.continuous.comp_continuous (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous) (fun p=>⟨p,rfl⟩)
  have cf:Continuous f:=nf.inner continuous_const
  rcases mul_neg_iff.mp sign with h|h
  · rw [abs_of_pos h.1] at pri
    rw [abs_of_neg h.2] at sec
    obtain ⟨_,⟨t,rfl⟩,e⟩:=(isPreconnected_range γ.continuous).intermediate_value γ.target_mem_range γ.source_mem_range cf.continuousOn
      (show y∈Icc (f w) (f u) from ⟨by linarith only [sec,hy.1],hy.2.trans pri⟩)
    exact ⟨t,e⟩
  · rw [abs_of_neg h.1] at pri
    rw [abs_of_pos h.2] at sec
    obtain ⟨_,⟨t,rfl⟩,e⟩:=(isPreconnected_range γ.continuous).intermediate_value γ.source_mem_range γ.target_mem_range cf.continuousOn
      (show y∈Icc (f u) (f w) from ⟨by linarith only [pri,hy.1],hy.2.trans sec⟩)
    exact ⟨t,e⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_same_short_curve_between_the_two_actual_spiral_sheets_sweeps_all_frame_latitudes_up_to_the_quadratic_slope_error
