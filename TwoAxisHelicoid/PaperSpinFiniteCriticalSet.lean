import TwoAxisHelicoid.PaperSpinNullMorseLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff SmoothPlanarSpin Gradient BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_morse_critical_points_finite {g : Y→ℝ} (sg : ContMDiff Rplane 𝓘(ℝ) ∞ g)
    {K : Set Y} (compact : IsCompact K) (morse : ∀ y∈K,spinSurfaceMorseAt g y) :
    (K ∩ {y | ¬spinSurfaceRegularAt g y}).Finite := by
  classical
  have ro : IsOpen {y:Y | spinSurfaceRegularAt g y} := by
    let F (_p : ℝ) (y:Y) := g y
    have op := spin_surface_family_regular_open F (fun a p z hz=>by
      have cs : ContDiffAt ℝ ∞ (g ∘ (chartAt ℂ a).symm) z := (sg.contMDiffAt.comp z (smoothSurfaceChartInverse_at a hz)).contDiffAt
      exact ContDiffAt.comp (g:=g ∘ (chartAt ℂ a).symm) (f:=Prod.snd) (p,z) cs contDiffAt_snd)
    exact op.preimage (show Continuous (fun y:Y=>((0:ℝ),y)) from continuous_const.prodMk continuous_id)
  apply (compact.inter_right ro.isClosed_compl).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro y ⟨yk,yc⟩
  obtain ⟨a,ys,hy⟩ := morse y yk
  let c := chartAt ℂ a
  let G := gradient (g ∘ c.symm)
  have vanish (w:Y) (ws:w∈c.source) (bad:¬spinSurfaceRegularAt g w) : G (c w)=0 := by
    have dz : fderiv ℝ (g ∘ c.symm) (c w)=0 := not_not.mp (fun n=>bad ⟨a,ws,n⟩)
    change (toDual ℝ ℂ).symm _=0
    rw [dz,map_zero]
  have zy := vanish y ys yc
  have hd := hy zy
  let D := fderiv ℝ G (c y)
  let A := D.toContinuousLinearEquivOfDetNeZero hd
  have sf : ContDiffAt ℝ ∞ (g ∘ c.symm) (c y) := (sg.contMDiffAt.comp _ (smoothSurfaceChartInverse_at a (c.map_source ys))).contDiffAt
  have sG : ContDiffAt ℝ ∞ G (c y) :=
    (toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp (c y) (sf.fderiv_right (by simp))
  have da : HasFDerivAt G (A:ℂ→L[ℝ]ℂ) (c y) := by
    change HasFDerivAt G (D.toContinuousLinearEquivOfDetNeZero hd : ℂ→L[ℝ]ℂ) (c y)
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (sG.differentiableAt (by simp)).hasFDerivAt
  have strict := sG.hasStrictFDerivAt' da (by simp)
  let e := strict.toOpenPartialHomeomorph G
  have cy : c y∈e.source := strict.mem_toOpenPartialHomeomorph_source
  refine ⟨c.source ∩ c ⁻¹' e.source,c.isOpen_inter_preimage e.open_source,?_⟩
  ext w
  constructor
  · rintro ⟨⟨ws,we⟩,_,bad⟩
    apply c.injOn ws ys
    apply e.injOn we cy
    exact (vanish w ws bad).trans zy.symm
  · rintro rfl
    exact ⟨⟨ys,cy⟩,yk,yc⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_morse_critical_points_finite
