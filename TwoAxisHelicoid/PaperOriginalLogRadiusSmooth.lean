import TwoAxisHelicoid.PaperLocalLogRadialWeakEquation
import TwoAxisHelicoid.PaperRawEuclideanInducedMetric
import TwoAxisHelicoid.PaperRawEndPhysicalCompanionCommonNormal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Manifold Complex Matrix
open scoped Manifold ContDiff RealInnerProductSpace

def PaperSurface.physicalLogRadius (s:PaperSurface) (p:s.carrier):ℝ:=
  Real.log (1+‖coordinateToEuclidean (s.position p)‖^2)

theorem PaperSurface.physical_log_radius_smooth (s:PaperSurface):
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ s.physicalLogRadius := by
  let X:=coordinateToEuclidean ∘ s.position
  have xs:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X:=s.physical_position_smooth_immersion.1
  have t:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun p=>1+‖X p‖^2):=
    contMDiff_const.add ((contDiff_norm_sq ℝ).contMDiff.comp xs)
  intro p
  have pos:0<1+‖X p‖^2:=by positivity
  exact ((analyticAt_log pos).contDiffAt (n:=∞)).contMDiffAt.comp p (t p)

theorem PaperSurface.physical_log_radius_in_any_parameter (s:PaperSurface) (q:ℂ→s.carrier):
    s.physicalLogRadius ∘ q = fun z=>Real.log (1+s.position (q z) ⬝ᵥ s.position (q z)) := by
  funext z
  rw [Function.comp_apply,PaperSurface.physicalLogRadius,←real_inner_self_eq_norm_sq,disk_cartesian_inner]

end TwoAxisHelicoid.Paper
