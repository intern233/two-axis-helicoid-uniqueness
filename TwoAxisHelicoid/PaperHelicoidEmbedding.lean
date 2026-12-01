import TwoAxisHelicoid.PaperHelicoidMetric
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! The actual inverse, proper embedding and implicit equation of H_p,
with every nonzero signed pitch allowed, as in Definition-Lemma 2.2(1). -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Real Set Topology
open scoped ContDiff

def helicoidParameterInverse (p : ℝ) (x : E3) : ℝ × ℝ :=
  (x 0*cos (x 2/p)+x 1*sin (x 2/p),x 2/p)

theorem helicoidMap_contDiff (p : ℝ) : ContDiff ℝ ω (helicoidMap p) := by
  apply coordinateToEuclidean.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp <;> fun_prop

theorem helicoidParameterInverse_continuous (p : ℝ) : Continuous (helicoidParameterInverse p) := by
  unfold helicoidParameterInverse
  fun_prop

theorem helicoidParameterInverse_leftInverse {p : ℝ} (hp : p≠0) :
    Function.LeftInverse (helicoidParameterInverse p) (helicoidMap p) := by
  rintro ⟨r,θ⟩
  apply Prod.ext
  · change (r*cos θ)*cos (p*θ/p)+(r*sin θ)*sin (p*θ/p)=r
    rw [mul_div_cancel_left₀ θ hp]
    nlinarith [congrArg (fun x : ℝ => r*x) (sin_sq_add_cos_sq θ)]
  · change p*θ/p=θ
    exact mul_div_cancel_left₀ θ hp

theorem helicoidMap_isClosedEmbedding {p : ℝ} (hp : p≠0) :
    IsClosedEmbedding (helicoidMap p) :=
  (helicoidParameterInverse_leftInverse hp).isClosedEmbedding
    (helicoidParameterInverse_continuous p) (helicoidMap_contDiff p).continuous

theorem helicoidMap_isProperMap {p : ℝ} (hp : p≠0) : IsProperMap (helicoidMap p) :=
  (helicoidMap_isClosedEmbedding hp).isProperMap

/-- The literal implicit equation of the whole helicoid, in Euclidean
space, rather than an asymptotic or local version of that equation. -/
theorem helicoidSurface_implicit_equation {p : ℝ} (hp : p≠0) :
    helicoidSurface p={x : E3 | x 0*sin (x 2/p)=x 1*cos (x 2/p)} := by
  ext x
  constructor
  · rintro ⟨⟨r,θ⟩,rfl⟩
    change (r*cos θ)*sin (p*θ/p)=(r*sin θ)*cos (p*θ/p)
    rw [mul_div_cancel_left₀ θ hp]
    ring
  · intro relation
    refine ⟨helicoidParameterInverse p x,?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · change (x 0*cos (x 2/p)+x 1*sin (x 2/p))*cos (x 2/p)=x 0
      have h := congrArg (fun z : ℝ => z*sin (x 2/p)) relation
      have trig := congrArg (fun z : ℝ => x 0*z) (sin_sq_add_cos_sq (x 2/p))
      dsimp only at h trig
      nlinarith
    · change (x 0*cos (x 2/p)+x 1*sin (x 2/p))*sin (x 2/p)=x 1
      have h := congrArg (fun z : ℝ => z*cos (x 2/p)) relation
      have trig := congrArg (fun z : ℝ => x 1*z) (sin_sq_add_cos_sq (x 2/p))
      dsimp only at h trig
      nlinarith
    · change p*(x 2/p)=x 2
      exact mul_div_cancel₀ (x 2) hp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.helicoidMap_isClosedEmbedding
#print axioms TwoAxisHelicoid.Paper.helicoidMap_isProperMap
#print axioms TwoAxisHelicoid.Paper.helicoidSurface_implicit_equation
