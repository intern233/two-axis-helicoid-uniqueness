import TwoAxisHelicoid.PaperSpinSaddleLocalizedResolutions
import TwoAxisHelicoid.PaperSpinCoorientedLevelCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Bundle Manifold
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
theorem spin_small_localized_level_regular {f w:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    (sw:ContMDiff Rplane 𝓘(ℝ) ∞ w) (bounds:∀y,w y∈Icc 0 1)
    {h η:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (h-η) (h+η)))
    {p:Y} (height:f p=h) (plateau:w =ᶠ[𝓝 p] 1)
    (regular:∀y,f y∈Icc (h-η) (h+η)→y≠p→spinSurfaceRegularAt f y) :
    ∃δ:ℝ,0<δ ∧ ∀s:ℝ,s≠0→|s|<δ→∀y,f y=h+w y*s→spinSurfaceRegularAt (fun x=>f x-w x*s) y := by
  let G (s:ℝ) (x:Y):=f x-w x*s
  let O:=interior {x:Y | w x=1}
  have po:p∈O:=mem_interior_iff_mem_nhds.mpr plateau
  let K:=f ⁻¹' Icc (h-η) (h+η) \ O
  have ck:IsCompact K :=compact.diff isOpen_interior
  have rg (x:Y) (hx:x∈K):spinSurfaceRegularAt (G 0) x := by
    have m:=regular x hx.1 (fun eq=>hx.2 (eq ▸ po))
    simpa only [G,mul_zero,sub_zero] using m
  have smooth (a:Y) (s:ℝ) (z:ℂ) (tgt:z∈(chartAt ℂ a).target) :
      ContDiffAt ℝ ∞ (fun q:ℝ × ℂ=>G q.1 ((chartAt ℂ a).symm q.2)) (s,z) := by
    have cf:ContDiffAt ℝ ∞ (f ∘ (chartAt ℂ a).symm) z := (sf.contMDiffAt.comp z (smoothSurfaceChartInverse_at a tgt)).contDiffAt
    have cw:ContDiffAt ℝ ∞ (w ∘ (chartAt ℂ a).symm) z := (sw.contMDiffAt.comp z (smoothSurfaceChartInverse_at a tgt)).contDiffAt
    exact (cf.comp (s,z) contDiffAt_snd).sub ((cw.comp (s,z) contDiffAt_snd).mul contDiffAt_fst)
  have stable:=spin_surface_compact_regular_stability G smooth ck rg
  obtain ⟨d,dp,near⟩:=Metric.mem_nhds_iff.mp stable
  refine ⟨min d η,lt_min dp positive,?_⟩
  intro s sn ss y lev
  obtain ⟨sd,se⟩:=lt_min_iff.mp ss
  have band:f y∈Icc (h-η) (h+η) := by
    have v:|w y*s|≤|s| := by
      rw [abs_mul,abs_of_nonneg (bounds y).1]
      exact mul_le_of_le_one_left (abs_nonneg s) (bounds y).2
    rw [lev]
    have l:=abs_lt.mp (v.trans_lt se)
    exact ⟨by linarith [l.1],by linarith [l.2]⟩
  by_cases yo:y∈O
  · have h:w =ᶠ[𝓝 y] 1:=mem_interior_iff_mem_nhds.mp yo
    have ne:y≠p := by
      rintro rfl
      have hh:w y=1:=h.self_of_nhds
      rw [height,hh,one_mul] at lev
      exact sn (by linarith)
    apply (spin_height_constant_germ_regular (f:=f) (d:= -s) _).mpr (regular y band ne)
    filter_upwards [h] with x eq
    change w x=1 at eq
    rw [eq,one_mul,sub_eq_add_neg]
  · exact near (by rw [mem_ball,Real.dist_eq,sub_zero];exact sd) y ⟨band,yo⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_small_localized_level_regular
