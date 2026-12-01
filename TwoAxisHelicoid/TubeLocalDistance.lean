import TwoAxisHelicoid.TubeNearestPoint

/-!
The distance to a closed embedded regular surface near one of its points.

Let `e` be a regular chart around `m₀`. The normal coordinates `(ζ, τ)` of
the chart at `(e m₀, 0)` (inverse function theorem) describe every point
near `Y m₀`, and the distance to the whole surface equals `|τ|` there:
nearest points of nearby points lie in the chart, the displacement to a
nearest point is normal, and the local inverse identifies it.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ}

set_option maxHeartbeats 2000000 in
/-- Near a surface point, the distance to the surface is the absolute value
of the smooth normal coordinate of a chart around it. -/
theorem tube_local_normal_distance (embedded : IsClosedEmbedding Y)
    {e : OpenPartialHomeomorph M ℂ} (hr : RegularImmersionChart Y e) {m₀ : M}
    (hm₀ : m₀∈e.source) :
    ∃ (ζ : 𝔼 → ℂ) (τ : 𝔼 → ℝ),ζ (coordinateToEuclidean (Y m₀))=e m₀ ∧
      ∀ᶠ y in 𝓝 (coordinateToEuclidean (Y m₀)),
        ζ y∈e.target ∧ ContDiffAt ℝ ∞ τ y ∧ ContDiffAt ℝ ∞ ζ y ∧
        y=(coordinateToEuclidean ∘ (Y ∘ e.symm)) (ζ y)+
          τ y•euclideanUnitChartNormal (Y ∘ e.symm) (ζ y) ∧
        fderiv ℝ τ y=innerSL ℝ (euclideanUnitChartNormal (Y ∘ e.symm) (ζ y)) ∧
        (∀ w,fderiv ℝ (fderiv ℝ τ) y w=
          innerSL ℝ (fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (ζ y) (fderiv ℝ ζ y w))) ∧
        fderiv ℝ ζ y (euclideanUnitChartNormal (Y ∘ e.symm) (ζ y))=0 ∧
        (∀ w,⟪euclideanUnitChartNormal (Y ∘ e.symm) (ζ y),w⟫=0 →
          w=fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (ζ y) (fderiv ℝ ζ y w)+
            τ y•fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (ζ y) (fderiv ℝ ζ y w)) ∧
        infDist y (range (coordinateToEuclidean ∘ Y))=|τ y| := by
  have hz : e m₀∈e.target := e.map_source hm₀
  have nearTarget : ∀ᶠ w in 𝓝 (e m₀),w∈e.target := e.open_target.mem_nhds hz
  have parallel : Injective (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀)+
      (0:ℝ)•fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e m₀)) := by
    intro a b hab
    apply tube_chart_position_injective hr hz
    have h1 : ∀ c,(fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀)+
        (0:ℝ)•fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e m₀)) c=
          fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀) c := fun c => by
      show fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀) c+
        (0:ℝ)•fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e m₀) c=_
      rw [zero_smul,add_zero]
    rw [h1,h1] at hab
    exact hab
  obtain ⟨D⟩ := normal_coordinate_data (P := coordinateToEuclidean ∘ (Y ∘ e.symm))
    (N := euclideanUnitChartNormal (Y ∘ e.symm)) (z₀ := e m₀) (t₀ := 0) (n := ∞) (by simp)
    (nearTarget.mono fun w hw => tube_chart_position_contDiffAt hr hw)
    (nearTarget.mono fun w hw => tube_chart_normal_contDiffAt hr hw)
    (nearTarget.mono fun w hw => tube_chart_normal_unit hr hw)
    (nearTarget.mono fun w hw => tube_chart_normal_tangent hr hw)
    parallel
  have center : (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀)+
      (0:ℝ)•euclideanUnitChartNormal (Y ∘ e.symm) (e m₀)=coordinateToEuclidean (Y m₀) := by
    rw [zero_smul,add_zero]
    simp only [Function.comp_apply,e.left_inv hm₀]
  have centerζ := D.center_ζ
  have smoothτ := D.smooth_τ
  have smoothζ := D.smooth_ζ
  have right := D.right
  have gradient := D.gradient
  have hessian := D.hessian
  have normalζ := D.normal_ζ
  have tangentζ := D.tangent_ζ
  rw [center] at centerζ smoothτ smoothζ right gradient hessian normalζ tangentζ
  -- The neighbourhood on which the normal map has the left inverse.
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp D.left
  obtain ⟨δ,δpos,hδ⟩ := Metric.mem_nhds_iff.mp hV
  have emb := tube_surface_isEmbedding embedded
  have srcNhd : e.source∩e ⁻¹' U∈𝓝 m₀ :=
    Filter.inter_mem (e.open_source.mem_nhds hm₀) ((e.continuousAt hm₀).preimage_mem_nhds hU)
  rw [emb.isInducing.nhds_eq_comap m₀] at srcNhd
  obtain ⟨O,hO,hOsub⟩ := Filter.mem_comap.mp srcNhd
  obtain ⟨ε,εpos,hε⟩ := Metric.mem_nhds_iff.mp hO
  have nearestNear : ∀ᶠ y in 𝓝 (coordinateToEuclidean (Y m₀)),
      infDist y (range (coordinateToEuclidean ∘ Y))=|D.τ y| := by
    filter_upwards [Metric.ball_mem_nhds (coordinateToEuclidean (Y m₀))
      (lt_min (half_pos εpos) δpos)] with y hy
    obtain ⟨m,hdist,nearest⟩ := tube_exists_nearest embedded ⟨m₀⟩ y
    have dy : dist y (coordinateToEuclidean (Y m))≤dist y (coordinateToEuclidean (Y m₀)) :=
      nearest m₀
    have hyc : dist y (coordinateToEuclidean (Y m₀))<min (ε/2) δ := hy
    have e1 := min_le_left (ε/2) δ
    have e2 := min_le_right (ε/2) δ
    have closeM : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y m₀))<ε := by
      have := dist_triangle (coordinateToEuclidean (Y m)) y (coordinateToEuclidean (Y m₀))
      rw [dist_comm (coordinateToEuclidean (Y m)) y] at this
      linarith
    have mIn : m∈e.source∩e ⁻¹' U := hOsub (hε closeM)
    have unitM := tube_chart_normal_unit hr (e.map_source mIn.1)
    have rep := tube_nearest_normal_representation hr mIn.1 nearest
    obtain ⟨s,hs⟩ : ∃ s,s=⟪euclideanUnitChartNormal (Y ∘ e.symm) (e m),
        y-coordinateToEuclidean (Y m)⟫ := ⟨_,rfl⟩
    rw [← hs] at rep
    have sSmall : |s|<δ := by
      have h1 : |s|≤‖y-coordinateToEuclidean (Y m)‖ := by
        rw [hs]
        have := abs_real_inner_le_norm (euclideanUnitChartNormal (Y ∘ e.symm) (e m))
          (y-coordinateToEuclidean (Y m))
        rwa [unitM,one_mul] at this
      rw [← dist_eq_norm] at h1
      linarith
    have mem : (e m,s)∈U ×ˢ V :=
      ⟨mIn.2,hδ (by rw [mem_ball,dist_zero_right,Real.norm_eq_abs]; exact sSmall)⟩
    have hq := sub mem
    have phi : normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm))
        (euclideanUnitChartNormal (Y ∘ e.symm)) (e m,s)=y := by
      show (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m)+s•euclideanUnitChartNormal (Y ∘ e.symm) (e m)=y
      simp only [Function.comp_apply,e.left_inv mIn.1]
      rw [← rep]
      abel
    have τy : D.τ y=s := by
      have := hq.1
      rw [phi] at this
      exact this
    rw [hdist,τy,dist_eq_norm,rep,norm_smul,unitM,mul_one,Real.norm_eq_abs]
  have ζtarget : ∀ᶠ y in 𝓝 (coordinateToEuclidean (Y m₀)),D.ζ y∈e.target := by
    have ζcont : ContinuousAt D.ζ (coordinateToEuclidean (Y m₀)) :=
      smoothζ.self_of_nhds.continuousAt
    have := ζcont.preimage_mem_nhds (t := e.target) (by rw [centerζ]; exact e.open_target.mem_nhds hz)
    exact this
  refine ⟨D.ζ,D.τ,centerζ,?_⟩
  filter_upwards [ζtarget,smoothτ,smoothζ,right,gradient,hessian,normalζ,tangentζ,nearestNear]
    with y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1,h2,h3,h4.symm,h5,h6,h7,h8,h9⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_local_normal_distance
