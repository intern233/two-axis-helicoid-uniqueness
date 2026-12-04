import TwoAxisHelicoid.PaperSpinRelativeMorsePerturbation
import TwoAxisHelicoid.PaperSpinNullSmoothRegularLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric InnerProductSpace
open scoped Topology Manifold ContDiff SmoothPlanarSpin Gradient BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinSurfaceMorseAt (g : Y→ℝ) (y : Y) : Prop :=
  ∃ a : Y,y∈(chartAt ℂ a).source ∧ let c:=chartAt ℂ a
    gradient (g ∘ c.symm) (c y)=0 → (fderiv ℝ (gradient (g ∘ c.symm)) (c y)).det≠0

theorem spin_morse_preserving_regular_zero {L : Set Y} (compact : IsCompact L)
    (f : Y→ℝ) (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f) (reg : ∀ y,f y=0 → spinSurfaceRegularAt f y) :
    ∃ g : Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ g ∧ (∀ y, f y=0 → g =ᶠ[𝓝 y] f) ∧
      (∀ y, g y=0 ↔ f y=0) ∧ (∀ y,0<g y ↔ 0<f y) ∧ (∀ y,g y<0 ↔ f y<0) ∧
      ∀ y∈L,spinSurfaceMorseAt g y := by
  classical
  let R := {y:Y | spinSurfaceRegularAt f y}
  have ro : IsOpen R := by
    let F (_p : ℝ) (y:Y) := f y
    have op := spin_surface_family_regular_open F (fun a p z hz=>by
      have cs : ContDiffAt ℝ ∞ (f ∘ (chartAt ℂ a).symm) z := (sf.contMDiffAt.comp z (smoothSurfaceChartInverse_at a hz)).contDiffAt
      exact ContDiffAt.comp (g:=f ∘ (chartAt ℂ a).symm) (f:=Prod.snd) (p,z) cs contDiffAt_snd)
    exact op.preimage (show Continuous (fun y:Y=>((0:ℝ),y)) from continuous_const.prodMk continuous_id)
  have qclosed : IsClosed (f '' (L \ R)) := ((compact.diff ro).image sf.continuous).isClosed
  have nz : 0∉f '' (L \ R) := by
    rintro ⟨y,⟨_,bad⟩,eq⟩
    exact bad (reg y eq)
  obtain ⟨r,rp,avoid⟩ := Metric.mem_nhds_iff.mp (qclosed.isOpen_compl.mem_nhds nz)
  let T := L ∩ {x | |f x|≤r/2}
  let K := L ∩ {x | r/2≤|f x|}
  let O := {x | r/4< |f x|}
  have ct : IsCompact T := compact.inter_right (isClosed_le sf.continuous.abs continuous_const)
  have ck : IsCompact K := compact.inter_right (isClosed_le continuous_const sf.continuous.abs)
  have op : IsOpen O := isOpen_lt continuous_const sf.continuous.abs
  have inc : K⊆O := fun _ h=>lt_of_lt_of_le (show r/4<r/2 by linarith) h.2
  have rt (y:Y) (hy:y∈T) : spinSurfaceRegularAt f y := by
    by_contra bad
    have inb : f y∈ball (0:ℝ) r := by rw [mem_ball,Real.dist_eq,sub_zero];linarith [show |f y|≤r/2 from hy.2]
    exact avoid inb ⟨y,⟨hy.1,bad⟩,rfl⟩
  obtain ⟨g,sg,_,support,small,safe,good⟩ :=
    compact_surface_morse_perturbation_preserving_regularity ck op inc f sf ct rt (r/4) (by linarith)
  have keep (y:Y) (out:y∉O) : g =ᶠ[𝓝 y] f := by
    have z := notMem_tsupport_iff_eventuallyEq.mp (fun m=>out (support m))
    filter_upwards [z] with w hw
    exact sub_eq_zero.mp hw
  have keep0 (y:Y) (fy:f y=0) : g =ᶠ[𝓝 y] f :=
    keep y (by change ¬r/4< |f y|;rw [fy,abs_zero];linarith)
  have pos (y:Y) : 0<g y ↔ 0<f y := by
    by_cases h : y∈O
    · change r/4< |f y| at h
      have e := abs_lt.mp (small y)
      rcases lt_or_ge (f y) 0 with n|p
      · rw [abs_of_neg n] at h
        exact ⟨fun a=>by linarith,fun a=>by linarith⟩
      · rw [abs_of_nonneg p] at h
        exact ⟨fun _=>by linarith,fun _=>by linarith⟩
    · rw [(keep y h).eq_of_nhds]
  have neg (y:Y) : g y<0 ↔ f y<0 := by
    by_cases h : y∈O
    · change r/4< |f y| at h
      have e := abs_lt.mp (small y)
      rcases lt_or_ge (f y) 0 with n|p
      · rw [abs_of_neg n] at h
        exact ⟨fun _=>n,fun _=>by linarith⟩
      · rw [abs_of_nonneg p] at h
        exact ⟨fun a=>by linarith,fun a=>by linarith⟩
    · rw [(keep y h).eq_of_nhds]
  refine ⟨g,sg,keep0,fun y=>?_,pos,neg,?_⟩
  · exact ⟨fun z=>le_antisymm (le_of_not_gt (fun h=>(ne_of_gt ((pos y).mpr h)) z))
      (le_of_not_gt (fun h=>(ne_of_lt ((neg y).mpr h)) z)),fun z=>(keep0 y z).eq_of_nhds.trans z⟩
  · intro y h
    rcases le_total (r/2) |f y| with hk|ht
    · exact good y ⟨h,hk⟩
    · obtain ⟨a,ys,nonzero⟩ := safe y ⟨h,ht⟩
      refine ⟨a,ys,fun zero=>False.elim (nonzero ?_)⟩
      rw [←toDual_gradient,zero,map_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_morse_preserving_regular_zero
