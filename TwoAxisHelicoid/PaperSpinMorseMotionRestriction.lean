import TwoAxisHelicoid.PaperSpinCriticalBandLocalization

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {f w:Y→ℝ} {h:ℝ}

def SpinCriticalBandMotion.restrict (B:SpinCriticalBandMotion f w h) {d:ℝ} (dp:0<d) (small:d≤B.radius) : SpinCriticalBandMotion f w h where
  T:=B.T
  radius:=d
  positive:=dp
  source u hu:=B.source u ⟨hu.1.trans small,hu.2⟩
  target y hy:=by
    obtain ⟨ys,eq,t⟩:=B.target y (hy.trans small)
    exact ⟨ys,eq,eq ▸ hy,t.2⟩

def SpinCriticalBandMotion.restrictedHomeomorph (B:SpinCriticalBandMotion f w h) (sf:ContMDiff Rp 𝓘(ℝ) ∞ f)
    {d:ℝ} (dp:0<d) (small:d≤B.radius) : spinLocalizedMorseBand f w h d ≃ₜ spinPhysicalMorseBand f h d :=
  (B.restrict dp small).homeomorph sf

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinCriticalBandMotion.restrictedHomeomorph
