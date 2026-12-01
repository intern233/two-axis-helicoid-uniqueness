import TwoAxisHelicoid.TwoFamilyMinimalContact
import Mathlib.Topology.Order.LeftRight

namespace TwoAxisHelicoid
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff

/-- A regular harmonic conformal surface touching one side of an
actual analytic foliation by regular minimal leaves coincides locally
with the contacting leaf. The conclusion is obtained from the proved
two-family first-contact principle. -/
theorem minimal_foliation_one_sided_contact {X : ℂ → Fin 3 → ℝ}
    {G : ℝ × ℂ → Fin 3 → ℝ} {f : (Fin 3 → ℝ) → ℝ}
    {t : ℝ} {a b : ℂ} (meet : X a=G (t,b))
    (hx : ∀ᶠ z in 𝓝 a, (∀ j, HarmonicAt (fun u => X u j) z) ∧ ConformalCoordinateDerivatives X z)
    (gx : AnalyticAt ℝ G (t,b))
    (hg : ∀ᶠ z in 𝓝 b, (∀ j, HarmonicAt (fun u => G (t,u) j) z) ∧ ConformalCoordinateDerivatives (fun u => G (t,u)) z)
    (ix : Function.Injective (fderiv ℝ X a))
    (ig : Function.Injective (fderiv ℝ (fun u => G (t,u)) b))
    {I : Set ℝ} {V : Set ℂ} (inn : I∈𝓝 t) (vn : V∈𝓝 b)
    (leaves : ∀ s∈I, ∀ v∈V, f (G (s,v))=s)
    (side : (∀ᶠ u in 𝓝 a, t≤f (X u)) ∨ (∀ᶠ u in 𝓝 a, f (X u)≤t)) :
    ∀ᶠ u in 𝓝 a, f (X u)=t := by
  let F := fun p : ℝ × ℂ => X p.2
  have ax : AnalyticAt ℝ X a := analyticAt_pi_iff.mpr fun j =>
    _root_.HarmonicAt.analyticAt (hx.self_of_nhds.1 j)
  have af : AnalyticAt ℝ F (t,a) := ax.comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt _)
  have separation : ∃ U∈𝓝 a, ∃ᶠ s in 𝓝 t, ∀ u∈U, ∀ v∈V, F (s,u)≠G (s,v) := by
    rcases side with above | below
    · refine ⟨{u | t≤f (X u)},above,?_⟩
      apply ((frequently_lt_nhds t).and_eventually inn).mono
      rintro s ⟨smaller,sin⟩ u hu v hv equal
      have level : f (X u)=s := (congrArg f equal).trans (leaves s sin v hv)
      exact smaller.not_ge (level ▸ hu)
    · refine ⟨{u | f (X u)≤t},below,?_⟩
      apply ((frequently_gt_nhds t).and_eventually inn).mono
      rintro s ⟨larger,sin⟩ u hu v hv equal
      have level : f (X u)=s := (congrArg f equal).trans (leaves s sin v hv)
      exact larger.not_ge (level ▸ hu)
  obtain ⟨U,un,sep⟩ := separation
  have coincident := two_minimal_families_first_contact (F:=F) (G:=G)
    meet af gx hx hg ix ig un vn sep
  filter_upwards [coincident] with u point
  obtain ⟨v,hv,equal⟩ := point
  exact (congrArg f equal.symm).trans (leaves t (mem_of_mem_nhds inn) v hv)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_foliation_one_sided_contact
