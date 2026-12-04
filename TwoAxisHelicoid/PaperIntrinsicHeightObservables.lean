import TwoAxisHelicoid.PaperIntrinsicRadialCauchy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The logarithms of the physical height and the physical radius
are 1-Lipschitz in the induced metric divided by height squared. -/
theorem intrinsic_height_coordinates_lipschitz {M:Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {X:M→E3}
    (sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 X) (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1)
    (pos:∀ p,0<T (X p))
    (speed:∀ (p:M) (v:TangentSpace 𝓘(ℝ,ℂ) p),Real.sqrt (g.inner p v v)=
      ‖mvfderiv 𝓘(ℝ,ℂ) X p v‖/T (X p)) :
    letI:=intrinsicSurfaceMetric g
    LipschitzWith 1 (fun p=>Real.log (T (X p))) ∧
      LipschitzWith 1 (fun p=>Real.log ‖X p‖) := by
  let _:=intrinsicSurfaceMetric g
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):M→Type _) := ⟨g.toRiemannianMetric⟩
  have control (v:E3) : ‖T v‖≤‖v‖ := (T.le_opNorm v).trans (by nlinarith only [mul_le_mul_of_nonneg_right unit (norm_nonneg v)])
  have hr (p:M) : T (X p)≤‖X p‖ := le_trans (le_abs_self _) (control _)
  have away (p:M) : X p≠0 := norm_ne_zero_iff.mp (ne_of_gt ((pos p).trans_le (hr p)))
  have obs (G:E3→ℝ) (sm:∀ p,ContDiffAt ℝ 1 G (X p))
      (bound:∀ p v,‖fderiv ℝ G (X p) v‖≤‖v‖/T (X p)) : LipschitzWith 1 (G ∘ X) := by
    have smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) 1 (G ∘ X) := fun p=>(sm p).contMDiffAt.comp p (sx p)
    intro p q
    simp only [ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist]
    apply edist_le_riemannianEDist_of_differential_bound smooth _ p q
    intro x v
    rw [mvfderiv_comp_apply x ((sm x).contMDiffAt.mdifferentiableAt one_ne_zero) (sx.mdifferentiable one_ne_zero x) v,mvfderiv_eq_fderiv]
    have nv : ‖v‖=Real.sqrt (g.inner x v v) := norm_eq_sqrt_real_inner v
    rw [nv,speed]
    exact bound _ _
  constructor
  · apply obs (fun y=>Real.log (T y)) (fun x=>T.contDiff.contDiffAt.log (pos x).ne')
    intro x v
    have dx := (Real.hasDerivAt_log (pos x).ne').comp_hasFDerivAt (X x) T.hasFDerivAt
    change ‖fderiv ℝ (Real.log ∘ T) (X x) v‖≤_
    rw [dx.fderiv]
    change ‖(T (X x))⁻¹ • T v‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos x).le),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (control v) (inv_nonneg.mpr (pos x).le)
  · apply obs (fun y=>Real.log ‖y‖)
      (fun x=>(contDiffAt_id.norm ℝ (away x)).log (norm_ne_zero_iff.mpr (away x)))
    intro x v
    exact (radial_log_direction_differentials (away x) v).1.trans
      (div_le_div_of_nonneg_left (norm_nonneg _) (pos x) (hr x))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.intrinsic_height_coordinates_lipschitz
