import TwoAxisHelicoid.PaperIntrinsicAffineCurveVelocity
import TwoAxisHelicoid.PaperTransverseCurveCoordinates

/-! Nonvanishing of chart velocities and transversality of two passing regular arcs
admit fixed-chart tests independent of the centered chart at their common point. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1100000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem crossingDeterminant_complex_mul (p a b : ℂ) :
    crossingDeterminant (p*a) (p*b)=Complex.normSq p*crossingDeterminant a b := by
  simp only [crossingDeterminant,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

theorem chartVelocity_complex_frame {f : ℝ → Y} {x : ℝ} (h : SmoothRegularSurfaceGerm f x)
    (y : Y) (m : f x∈(chartAt ℂ y).source) :
    let e := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y
    let L := e.continuousLinearEquivAt ℂ (f x) m
    deriv (chartAt ℂ y ∘ f) x=L (deriv (chartAt ℂ (f x) ∘ f) x) := by
  intro e L
  have eq := actual_curve_germ_tangent_chart h y m
  rw [e.apply_eq_prod_continuousLinearEquivAt ℂ (f x) m] at eq
  exact eq.symm

theorem SmoothRegularSurfaceGerm.fixed_chart_velocity_ne_zero {f : ℝ → Y} {x : ℝ} (h : SmoothRegularSurfaceGerm f x)
    (y : Y) (m : f x∈(chartAt ℂ y).source) :
    deriv (chartAt ℂ y ∘ f) x≠0 := by
  rw [chartVelocity_complex_frame h y m]
  intro zero
  apply h.regular
  let L := (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y).continuousLinearEquivAt ℂ (f x) m
  have hz : (deriv (chartAt ℂ (f x) ∘ f) x : TangentSpace 𝓘(ℂ) (f x)) = 0 :=
    L.injective (zero.trans (map_zero L).symm)
  exact hz

/-- A fixed chart yields exactly the same transversality test for an intersection
of two smooth regular curve germs as their canonical centered chart. -/
theorem two_surface_germs_transverse_in_fixed_chart_iff
    {f g : ℝ → Y} {x t : ℝ} (hf : SmoothRegularSurfaceGerm f x) (hg : SmoothRegularSurfaceGerm g t)
    (same : f x=g t) (y : Y) (m : f x∈(chartAt ℂ y).source) :
    crossingDeterminant (deriv (chartAt ℂ y ∘ f) x) (deriv (chartAt ℂ y ∘ g) t)≠0 ↔
    crossingDeterminant (deriv (chartAt ℂ (f x) ∘ f) x) (deriv (chartAt ℂ (f x) ∘ g) t)≠0 := by
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y
  let L := e.continuousLinearEquivAt ℂ (f x) m
  let oneT : TangentSpace 𝓘(ℂ) (f x) := (1 : ℂ)
  let p : ℂ := L oneT
  have non : p≠0 := fun z=>one_ne_zero (show (1 : ℂ) = 0 from L.injective (z.trans (map_zero L).symm))
  have scalar (a : ℂ) : L (a : TangentSpace 𝓘(ℂ) (f x))=p*a := by
    have h1 : (a : TangentSpace 𝓘(ℂ) (f x)) = a • oneT := by
      change a = a * 1
      ring
    calc L (a : TangentSpace 𝓘(ℂ) (f x)) = L (a • oneT) := congrArg L h1
         _ = _ := by rw [map_smul,smul_eq_mul,mul_comm]
  have frameF : deriv (chartAt ℂ y ∘ f) x=p*deriv (chartAt ℂ (f x) ∘ f) x :=
    (chartVelocity_complex_frame hf y m).trans (scalar _)
  have frameG : deriv (chartAt ℂ y ∘ g) t=p*deriv (chartAt ℂ (f x) ∘ g) t := by
    have e' := chartVelocity_complex_frame hg y (same ▸ m)
    have aux : ∀ (z : Y) (hz : z = f x) (mz : z ∈ (chartAt ℂ y).source),
        (e.continuousLinearEquivAt ℂ z mz) (deriv (chartAt ℂ z ∘ g) t) =
        p * deriv (chartAt ℂ (f x) ∘ g) t := by
      rintro _ rfl mz
      exact scalar _
    exact e'.trans (aux (g t) same.symm (same ▸ m))
  rw [frameF,frameG,crossingDeterminant_complex_mul]
  exact mul_ne_zero_iff_left (mt Complex.normSq_eq_zero.mp non)

end TwoAxisHelicoid.Paper
