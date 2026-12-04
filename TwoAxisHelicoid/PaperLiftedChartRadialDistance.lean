import TwoAxisHelicoid.PaperActualFiniteCollarMass

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Function MeasureTheory Topology Metric Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold NNReal ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A disk chart lifted into a covering disk has physical radial distance
bounded by the length of its own straight radii on the original surface. The
constant here depends only on the fixed original chart. -/
theorem lifted_parameter_chart_radial_distance_bound (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) RiemannUnitDisk)
    {r:ℝ} (rp:0<r) {C:ℝ} (cn:0≤C) {X Z:ℂ→E3} {f:ℂ→ℂ}
    (sf:ContDiffOn ℝ ∞ f (ball 0 r)) (maps:MapsTo f (ball 0 r) unitDiskOpen) (base:f 0=0)
    (eq:∀ z∈ball (0:ℂ) r,Z (f z)=X z) (away:∀ z∈ball (0:ℂ) r,X z≠0)
    (coef:∀ q:RiemannUnitDisk,∀ v:ℂ,Real.sqrt (g.inner q v v)=(‖Z q‖/‖fderiv ℝ Z q 1‖)⁻¹*‖v‖)
    (speed:∀ z∈ball (0:ℂ) r,∀ v:ℂ,‖fderiv ℝ Z (f z) 1‖*‖fderiv ℝ f z v‖=‖fderiv ℝ X z v‖)
    (bound:∀ z∈ball (0:ℂ) r,∀ v:ℂ,‖fderiv ℝ X z v‖≤C*‖X z‖*‖v‖):
    ∀ z (hz:z∈ball (0:ℂ) r),(riemannianEDistOf g ⟨0,mem_ball_self zero_lt_one⟩ ⟨f z,maps hz⟩).toReal≤C*r := by
  classical
  let V:=ball (0:ℂ) r
  let F:=fun z:ℂ=>if hz:z∈V then (⟨f z,maps hz⟩:RiemannUnitDisk) else ⟨0,mem_ball_self zero_lt_one⟩
  have feq(z:ℂ)(hz:z∈V):F z=⟨f z,maps hz⟩:=dite_eq_left hz
  have germ(z:ℂ)(hz:z∈V):(fun w=>(F w:ℂ))=ᶠ[𝓝 z] f:=mem_of_superset (isOpen_ball.mem_nhds hz) (fun w hw=>congrArg Subtype.val (feq w hw))
  have smooth:ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 F V:=by
    intro z hz
    apply (DifferentialGeometry.Manifold.contMDiffWithinAt_subtypeVal_comp_iff (I:=𝓘(ℝ,ℂ)) (J:=𝓘(ℝ,ℂ)) unitDiskOpen F V z).mp
    exact (((sf.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp)).congr_of_eventuallyEq (germ z hz)).contMDiffAt.contMDiffWithinAt
  have tangent(z:ℂ)(hz:z∈V)(v:ℂ):mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z v=fderiv ℝ f z v:=by
    rw [←mfderiv_subtypeVal_comp F z,mfderiv_eq_fderiv,(germ z hz).fderiv_eq]
    rfl
  intro z hz
  let B:ℝ≥0:=⟨C,cn⟩
  have center:(0:ℂ)∈V:=mem_ball_self rp
  have est:=riemannian_edist_le_on_convex_source g isOpen_ball smooth (Subset.rfl:V⊆V) (convex_ball _ _) (C:=B)
    (fun w hw v=>by
      rw [tangent w hw,coef,congrArg Subtype.val (feq w hw),eq w hw,inv_div]
      change ‖fderiv ℝ Z (f w) 1‖/‖X w‖*‖fderiv ℝ f w v‖≤C*‖v‖
      rw [div_mul_eq_mul_div,speed w hw,div_le_iff₀ (norm_pos_iff.mpr (away w hw))]
      simpa only [mul_right_comm C] using bound w hw v) center hz
  have upper:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top (0:ℂ) z)) est
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,edist_dist,ENNReal.toReal_ofReal dist_nonneg,dist_zero_left,
    feq 0 center,feq z hz] at upper
  have start:(⟨f 0,maps center⟩:RiemannUnitDisk)=⟨0,mem_ball_self zero_lt_one⟩:=Subtype.ext base
  rw [start] at upper
  exact upper.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le cn)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.lifted_parameter_chart_radial_distance_bound
