import TwoAxisHelicoid.PaperTransverseCurveResolution

/-! Local oriented smoothing at a transverse crossing on a Riemann surface. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The two pieces as maps into the original surface, including their actual arm values
and their actual derivatives in the chart at the crossing. -/
structure SurfaceCrossingResolution (u v : ℝ → Y) (W : Set Y) where
  scale : ℝ
  scale_pos : 0<scale
  first : ℝ → Y
  second : ℝ → Y
  first_left : ∀ t∈Icc (-1:ℝ) 0,first t=u (scale*(t-1))
  first_right : ∀ t∈Icc (1:ℝ) 2,first t=v (scale*t)
  second_left : ∀ t∈Icc (-1:ℝ) 0,second t=v (scale*(t-1))
  second_right : ∀ t∈Icc (1:ℝ) 2,second t=u (scale*t)
  first_smooth : ∀ t∈Icc (-1:ℝ) 2,ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ first t
  second_smooth : ∀ t∈Icc (-1:ℝ) 2,ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ second t
  first_in : ∀ t∈Icc (-1:ℝ) 2,first t ∈ W
  second_in : ∀ t∈Icc (-1:ℝ) 2,second t ∈ W
  first_chart : ∀ t∈Icc (-1:ℝ) 2,first t ∈ (chartAt ℂ (u 0)).source
  second_chart : ∀ t∈Icc (-1:ℝ) 2,second t ∈ (chartAt ℂ (u 0)).source
  first_velocity : ∀ t∈Icc (-1:ℝ) 2,deriv (chartAt ℂ (u 0) ∘ first) t ∈
    crossingTangentCone (deriv (chartAt ℂ (u 0) ∘ u) 0) (deriv (chartAt ℂ (u 0) ∘ v) 0)
  second_velocity : ∀ t∈Icc (-1:ℝ) 2,deriv (chartAt ℂ (u 0) ∘ second) t ∈
    crossingTangentCone (deriv (chartAt ℂ (u 0) ∘ u) 0) (deriv (chartAt ℂ (u 0) ∘ v) 0)
  first_injective : InjOn first (Icc (-1:ℝ) 2)
  second_injective : InjOn second (Icc (-1:ℝ) 2)
  disjoint : Disjoint (first '' Icc (-1:ℝ) 2) (second '' Icc (-1:ℝ) 2)

private theorem crossingChart_smooth_at (y : Y) {w : Y} (h : w∈(chartAt ℂ y).source) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (chartAt ℂ y) w := by
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) y) h)
  exact contMDiffAt_iff.mpr ⟨hc,(hd.restrict_scalars ℝ).of_le (by simp)⟩

private theorem crossingChartInverse_smooth_at (y : Y) {z : ℂ} (h : z∈(chartAt ℂ y).target) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (chartAt ℂ y).symm z := by
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) y) h)
  exact contMDiffAt_iff.mpr ⟨hc,(hd.restrict_scalars ℝ).of_le (by simp)⟩

/-- Two actual smooth transverse surface curves admit disjoint local oriented resolutions
inside every prescribed open neighborhood, with parameter cut size below every positive bound. -/
theorem surface_transverse_curves_have_local_resolution {u v : ℝ → Y}
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ u) (hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ v)
    (cross : u 0=v 0) {W : Set Y} (ow : IsOpen W) (cw : u 0∈W)
    (transverse : crossingDeterminant
      (deriv (chartAt ℂ (u 0) ∘ u) 0) (deriv (chartAt ℂ (u 0) ∘ v) 0)≠0)
    (upper : ℝ) (hp : 0<upper) :
    ∃ R : SurfaceCrossingResolution u v W,R.scale<upper := by
  let e := chartAt ℂ (u 0)
  let U := u ⁻¹' e.source
  let V := v ⁻¹' e.source
  have ou : IsOpen U := e.open_source.preimage hu.continuous
  have ov : IsOpen V := e.open_source.preimage hv.continuous
  have zu : (0:ℝ)∈U := mem_chart_source ℂ (u 0)
  have zv : (0:ℝ)∈V := by change v 0∈(chartAt ℂ (u 0)).source; rw [←cross]; exact zu
  have su : ContDiffOn ℝ ∞ (e ∘ u) U := fun t ht =>
    ((crossingChart_smooth_at (u 0) ht).comp t (hu t)).contDiffAt.contDiffWithinAt
  have sv : ContDiffOn ℝ ∞ (e ∘ v) V := fun t ht =>
    ((crossingChart_smooth_at (u 0) ht).comp t (hv t)).contDiffAt.contDiffWithinAt
  let N := e.target ∩ e.symm ⁻¹' W
  have on : IsOpen N := e.isOpen_inter_preimage_symm ow
  have zn : (e ∘ u) 0∈N := ⟨e.map_source zu,by change e.symm (e (u 0))∈W; rwa [e.left_inv zu]⟩
  obtain ⟨ε,eps,memb⟩ := Metric.mem_nhds_iff.mp ((ou.inter ov).mem_nhds (show (0:ℝ)∈U∩V from ⟨zu,zv⟩))
  obtain ⟨R,small⟩ := regular_transverse_germs_have_local_resolution_at_scale ou ov zu zv su sv N
    (on.mem_nhds zn) (congrArg e cross) transverse (min upper (ε/3)) (lt_min hp (by positivity))
  have se : R.scale<ε/3 := small.trans_le (min_le_right _ _)
  have sr : 0<R.scale := R.scale_pos
  have mu {s : ℝ} (low : -2*R.scale≤ s) (high : s≤2*R.scale) : s ∈ U∩V := by
    apply memb
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith
  have ml {t : ℝ} (ht : t∈Icc (-1:ℝ) 0) : R.scale*(t-1)∈U∩V :=
    mu (by nlinarith [mul_nonneg sr.le (show 0≤t+1 by linarith [ht.1])])
      (by nlinarith [mul_nonneg sr.le (show 0≤-t by linarith [ht.2])])
  have mr {t : ℝ} (ht : t∈Icc (1:ℝ) 2) : R.scale*t∈U∩V :=
    mu (by nlinarith [mul_nonneg sr.le (show 0≤t by linarith [ht.1])])
      (by nlinarith [mul_nonneg sr.le (show 0≤2-t by linarith [ht.2])])
  let lift := fun (g : ℝ → ℂ) => e.symm ∘ g
  let C := crossingTangentCone (deriv (e ∘ u) 0) (deriv (e ∘ v) 0)
  have verified (g : ℝ → ℂ) (t : ℝ) (hs : ContDiffAt ℝ ∞ g t)
      (hin : g t∈N) (hvel : deriv g t∈C) :
      ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (lift g) t ∧ lift g t∈W ∧
      lift g t∈e.source ∧ deriv (e ∘ lift g) t∈C := by
    have eq : e ∘ lift g =ᶠ[𝓝 t] g := by
      filter_upwards [hs.continuousAt (e.open_target.mem_nhds hin.1)] with s hs'
      exact e.right_inv hs'
    exact ⟨(crossingChartInverse_smooth_at (u 0) hin.1).comp t hs.contMDiffAt,
      hin.2,e.map_target hin.1,eq.deriv_eq.symm ▸ hvel⟩
  have p₁ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) :=
    verified R.first t (R.first_smooth t ht) (R.first_neighborhood t ht) (R.first_cone t ht)
  have p₂ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) :=
    verified R.second t (R.second_smooth t ht) (R.second_neighborhood t ht) (R.second_cone t ht)
  have recover (g : ℝ → ℂ) (s : ℝ) (h : g s∈N) : e (lift g s)=g s := e.right_inv h.1
  have inj (g : ℝ → ℂ) (mem : ∀ s∈Icc (-1:ℝ) 2,g s∈N) (hi : InjOn g (Icc (-1:ℝ) 2)) :
      InjOn (lift g) (Icc (-1:ℝ) 2) := by
    intro s hs t ht h
    exact hi hs ht ((recover g s (mem s hs)).symm.trans ((congrArg e h).trans (recover g t (mem t ht))))
  refine ⟨⟨R.scale,sr,lift R.first,lift R.second,?_,?_,?_,?_,
    fun t h=>(p₁ t h).1,fun t h=>(p₂ t h).1,fun t h=>(p₁ t h).2.1,fun t h=>(p₂ t h).2.1,
    fun t h=>(p₁ t h).2.2.1,fun t h=>(p₂ t h).2.2.1,fun t h=>(p₁ t h).2.2.2,fun t h=>(p₂ t h).2.2.2,
    inj _ R.first_neighborhood R.first_injective,inj _ R.second_neighborhood R.second_injective,?_⟩,
    small.trans_le (min_le_left _ _)⟩
  · intro t ht; change e.symm (R.first t)=_; rw [R.first_left t ht.2]; exact e.left_inv (ml ht).1
  · intro t ht; change e.symm (R.first t)=_; rw [R.first_right t ht.1]; exact e.left_inv (mr ht).2
  · intro t ht; change e.symm (R.second t)=_; rw [R.second_left t ht.2]; exact e.left_inv (ml ht).2
  · intro t ht; change e.symm (R.second t)=_; rw [R.second_right t ht.1]; exact e.left_inv (mr ht).1
  · apply Set.disjoint_left.mpr
    rintro z ⟨s,hs,rfl⟩ ⟨t,ht,heq⟩
    have eq := (recover R.second t (R.second_neighborhood t ht)).symm.trans
      ((congrArg e heq).trans (recover R.first s (R.first_neighborhood s hs)))
    exact Set.disjoint_left.mp R.disjoint ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩

end
end TwoAxisHelicoid.Paper
