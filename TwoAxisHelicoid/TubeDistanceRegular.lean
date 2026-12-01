import TwoAxisHelicoid.TubeLocalDistance
import TwoAxisHelicoid.TubeDistanceSigned
import TwoAxisHelicoid.EmbeddedMinimalParametrization

/-!
The distance to a closed embedded regular minimal surface, off the surface
and close to it.

* `tube_distance_regular_near`: near each surface point, at every point off
  the surface the distance is `C^∞`, has unit gradient, its Hessian kills the
  gradient, and it has nonpositive Hessian trace on conformal pairs
  orthogonal to the gradient (mean convexity of the parallel surfaces).
* `tube_distance_regular_compact`: the same uniformly for points of a compact
  set at distance in `(0, r)`.
* `tube_signed_normal_coordinate`: near each surface point there is a
  `C^∞` signed coordinate `t` with `|t| = d`, `t = 0` exactly on the surface
  and `‖Dt‖ = 1`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

set_option maxHeartbeats 4000000 in
/-- Barrier properties of the distance near a surface point. -/
theorem tube_distance_regular_near (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (m₀ : M) :
    ∃ ρ>0,∀ y∈ball (coordinateToEuclidean (Y m₀)) ρ,
      0 < infDist y (range (coordinateToEuclidean ∘ Y)) →
        TubeDistanceRegularAt (range (coordinateToEuclidean ∘ Y)) y := by
  have hr := regular m₀
  have hm₀ : m₀∈(chartAt ℂ m₀).source := mem_chart_source ℂ m₀
  have hz : (chartAt ℂ m₀) m₀∈(chartAt ℂ m₀).target := (chartAt ℂ m₀).map_source hm₀
  obtain ⟨ζ,τ,centerζ,near⟩ := tube_local_normal_distance embedded hr hm₀
  obtain ⟨K,K0,hK⟩ := tube_chart_shape_local_bound hr hz
  have ζcont : ContinuousAt ζ (coordinateToEuclidean (Y m₀)) :=
    near.self_of_nhds.2.2.1.continuousAt
  rw [← centerζ] at hK
  have boundNear := ζcont.eventually hK
  obtain ⟨ρ₀,ρ₀pos,hρ₀⟩ := Metric.mem_nhds_iff.mp (near.and boundNear)
  refine ⟨min ρ₀ (1/(K+1)),lt_min ρ₀pos (by positivity),?_⟩
  intro y hy dpos
  have hy₀ : y∈ball (coordinateToEuclidean (Y m₀)) ρ₀ := ball_subset_ball (min_le_left _ _) hy
  obtain ⟨⟨target,sτ,_,_,grad,hess,nζ,tang,hd⟩,bnd⟩ := hρ₀ hy₀
  have absNear : (fun x => infDist x (range (coordinateToEuclidean ∘ Y)))=ᶠ[𝓝 y]
      fun x => |τ x| := by
    filter_upwards [isOpen_ball.mem_nhds hy₀] with x hx
    exact (hρ₀ hx).1.2.2.2.2.2.2.2.2
  have dle : infDist y (range (coordinateToEuclidean ∘ Y))≤
      dist y (coordinateToEuclidean (Y m₀)) :=
    infDist_le_dist_of_mem ⟨m₀,rfl⟩
  have dsmall : infDist y (range (coordinateToEuclidean ∘ Y))<1/(K+1) :=
    lt_of_le_of_lt dle (lt_of_lt_of_le hy (min_le_right _ _))
  have small : infDist y (range (coordinateToEuclidean ∘ Y))*K<1 := by
    have h1 : infDist y (range (coordinateToEuclidean ∘ Y))*(K+1)<1 := by
      rwa [lt_div_iff₀ (by positivity)] at dsmall
    nlinarith [infDist_nonneg (x := y) (s := range (coordinateToEuclidean ∘ Y))]
  have meanZero : coordinateMeanCurvature (Y ∘ (chartAt ℂ m₀).symm) (ζ y)=0 :=
    embedded_minimal_surface_parameter embedded.isEmbedding regular minimal (hr (ζ y) target).1
  have traceAt : ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ →
      ⟪euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm) (ζ y),w₁⟫=0 →
      ⟪euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm) (ζ y),w₂⟫=0 →
      ∀ σ t : ℝ,(σ=1 ∨ σ=-1) → τ y=σ*t → 0≤t → t*K<1 →
        σ*fderiv ℝ (fderiv ℝ τ) y w₁ w₁+σ*fderiv ℝ (fderiv ℝ τ) y w₂ w₂≤0 := by
    intro w₁ w₂ o q h₁ h₂ σ t hσ ht t0 tk
    rw [hess w₁,hess w₂,innerSL_apply_apply,innerSL_apply_apply]
    exact tube_signed_shape_trace hσ ht t0 tk (tube_chart_normal_derivative_tangent hr target)
      (tube_chart_shape_symmetric hr target) (tube_chart_shape_minimal hr target meanZero) bnd
      tang o q h₁ h₂
  have τne : τ y≠0 := by
    intro h0
    rw [hd,h0,abs_zero] at dpos
    exact lt_irrefl _ dpos
  have unitN := tube_chart_normal_unit hr target
  have kernel : fderiv ℝ (fderiv ℝ τ) y
      (euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm) (ζ y))=0 := by
    rw [hess,nζ,map_zero,map_zero]
  rcases lt_or_gt_of_ne τne with neg|pos
  · have eqNear : (fun x => infDist x (range (coordinateToEuclidean ∘ Y)))=ᶠ[𝓝 y]
        fun x => (-1)*τ x := by
      filter_upwards [absNear,sτ.continuousAt.eventually (gt_mem_nhds neg)] with x hx hneg
      rw [hx,abs_of_neg hneg]
      ring
    refine tube_regular_of_signed (Or.inr rfl) eqNear sτ unitN grad kernel ?_
    intro w₁ w₂ o q h₁ h₂
    exact traceAt w₁ w₂ o q h₁ h₂ (-1) (-τ y) (Or.inr rfl) (by ring) (by linarith)
      (by rw [← abs_of_neg neg,← hd]; exact small)
  · have eqNear : (fun x => infDist x (range (coordinateToEuclidean ∘ Y)))=ᶠ[𝓝 y]
        fun x => 1*τ x := by
      filter_upwards [absNear,sτ.continuousAt.eventually (lt_mem_nhds pos)] with x hx hpos
      rw [hx,abs_of_pos hpos]
      ring
    refine tube_regular_of_signed (Or.inl rfl) eqNear sτ unitN grad kernel ?_
    intro w₁ w₂ o q h₁ h₂
    exact traceAt w₁ w₂ o q h₁ h₂ 1 (τ y) (Or.inl rfl) (by ring) pos.le
      (by rw [← abs_of_pos pos,← hd]; exact small)

/-- Barrier properties of the distance on a compact set, at small positive
distance. -/
theorem tube_distance_regular_compact (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {C : Set 𝔼} (compact : IsCompact C) :
    ∃ r>0,∀ x∈C,0 < infDist x (range (coordinateToEuclidean ∘ Y)) →
      infDist x (range (coordinateToEuclidean ∘ Y))<r →
        TubeDistanceRegularAt (range (coordinateToEuclidean ∘ Y)) x := by
  choose ρ ρpos hρ using tube_distance_regular_near embedded regular minimal
  have Tc : IsCompact (cthickening 1 C∩range (coordinateToEuclidean ∘ Y)) :=
    compact.cthickening.inter_right (tube_surface_isClosed embedded)
  have cover : cthickening 1 C∩range (coordinateToEuclidean ∘ Y)⊆
      ⋃ m,ball (coordinateToEuclidean (Y m)) (ρ m) := by
    rintro q ⟨_,m,rfl⟩
    exact mem_iUnion.mpr ⟨m,mem_ball_self (ρpos m)⟩
  obtain ⟨δ,δpos,hδ⟩ := lebesgue_number_lemma_of_metric Tc (fun m => isOpen_ball) cover
  refine ⟨min δ 1,lt_min δpos one_pos,?_⟩
  intro x hx dpos dsmall
  have ne : (range (coordinateToEuclidean ∘ Y)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h,infDist_empty] at dpos
    exact lt_irrefl _ dpos
  obtain ⟨_,⟨m,rfl⟩⟩ := ne
  obtain ⟨q,hdist,_⟩ := tube_exists_nearest embedded ⟨m⟩ x
  have close : dist x (coordinateToEuclidean (Y q))<min δ 1 := by rw [← hdist]; exact dsmall
  have qT : coordinateToEuclidean (Y q)∈cthickening 1 C∩range (coordinateToEuclidean ∘ Y) := by
    refine ⟨mem_cthickening_of_dist_le _ x 1 C hx ?_,q,rfl⟩
    rw [dist_comm]
    exact (lt_of_lt_of_le close (min_le_right _ _)).le
  obtain ⟨m',hm'⟩ := hδ _ qT
  apply hρ m' x (hm' ?_) dpos
  rw [mem_ball]
  exact lt_of_lt_of_le close (min_le_left _ _)

/-- The barrier facts for `d = infDist · Σ`, with the conclusion spelled out. -/
theorem tube_distance_function_barrier (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {C : Set 𝔼} (compact : IsCompact C) :
    ∃ r>0,∀ x∈C,0 < infDist x (range (coordinateToEuclidean ∘ Y)) →
      infDist x (range (coordinateToEuclidean ∘ Y))<r →
        ContDiffAt ℝ ∞ (fun y => infDist y (range (coordinateToEuclidean ∘ Y))) x ∧
        ‖fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y))) x‖=1 ∧
        fderiv ℝ (fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y)))) x
          ((toDual ℝ 𝔼).symm
            (fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y))) x))=0 ∧
        ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ →
          fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y))) x w₁=0 →
          fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y))) x w₂=0 →
            fderiv ℝ (fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y)))) x w₁ w₁+
              fderiv ℝ (fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y)))) x w₂ w₂≤0 :=
  tube_distance_regular_compact embedded regular minimal compact

/-- A smooth local signed distance near every surface point. -/
theorem tube_signed_normal_coordinate (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q)) (m₀ : M) :
    ∃ (W : Set 𝔼) (t : 𝔼 → ℝ),IsOpen W ∧ coordinateToEuclidean (Y m₀)∈W ∧
      ContDiffOn ℝ ∞ t W ∧ (∀ y∈W,t y=0 ↔ y∈range (coordinateToEuclidean ∘ Y)) ∧
      (∀ y∈W,|t y|=infDist y (range (coordinateToEuclidean ∘ Y))) ∧
      ∀ y∈W,‖fderiv ℝ t y‖=1 := by
  obtain ⟨ζ,τ,_,near⟩ := tube_local_normal_distance embedded (regular m₀) (mem_chart_source ℂ m₀)
  obtain ⟨ρ,ρpos,hρ⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨ball (coordinateToEuclidean (Y m₀)) ρ,τ,isOpen_ball,mem_ball_self ρpos,?_,?_,?_,?_⟩
  · intro y hy
    exact (hρ hy).2.1.contDiffWithinAt
  · intro y hy
    have h := (hρ hy).2.2.2.2.2.2.2.2
    rw [← abs_eq_zero,← h]
    exact ((tube_surface_isClosed embedded).mem_iff_infDist_zero ⟨_,m₀,rfl⟩).symm
  · intro y hy
    exact ((hρ hy).2.2.2.2.2.2.2.2).symm
  · intro y hy
    rw [(hρ hy).2.2.2.2.1,innerSL_apply_norm]
    exact tube_chart_normal_unit (regular m₀) (hρ hy).1

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_distance_regular_near
#print axioms TwoAxisHelicoid.tube_distance_regular_compact
#print axioms TwoAxisHelicoid.tube_distance_function_barrier
#print axioms TwoAxisHelicoid.tube_signed_normal_coordinate
