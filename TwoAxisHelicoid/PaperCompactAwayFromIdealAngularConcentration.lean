import TwoAxisHelicoid.PaperIdealPointSpatialCompactness
import TwoAxisHelicoid.PaperMarkedNormalizedAreaConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped ENNReal
/-- A compact physical region disjoint from a joint angular blow-up set
has bounded rescaled mass from one whole angular neighborhood, along
the original ultrafilter. The same neighborhood works on the entire compact. -/
theorem compact_away_from_joint_angular_concentration_has_bounded_marked_mass
    (s:PaperSurface) (a:ℕ→ℝ) (l:Ultrafilter ℕ) (u:ℂ) (T:Set ℂ→Set s.carrier) (mono:Monotone T)
    {K:Set E3} (ck:IsCompact K)
    (away:∀x∈K,¬∀V∈𝓝 u,x∈areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ)):
    ∃V∈𝓝 u,∃B:ℕ,∀ᶠ i in l,s.rescaledAreaFrom (T V) a i K≤(B:ℝ≥0∞):=by
  by_contra no
  have hit(V:Set ℂ)(nv:V∈𝓝 u):∃x∈K,x∈areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ):=by
    apply s.compact_large_area_from_has_concentration_point _ _ _ ck
    apply ENNReal.tendsto_nhds_top
    intro b
    apply (Ultrafilter.frequently_iff_eventually (f:=l)).mp
    change ¬∀ᶠ i in (l:Filter ℕ),¬(b:ℝ≥0∞)<s.rescaledAreaFrom (T V) a i K
    intro bounded
    exact no ⟨V,nv,b,bounded.mono (fun i hi=>le_of_not_gt hi)⟩
  obtain ⟨x,hx,all⟩:=ideal_point_joint_spatial_compactness u ck
    (fun V=>areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ))
    (fun _=>areaConcentrationSet_closed _ _) ((s.concentrationFrom_mono a l).comp mono) hit
  exact away x hx all
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_away_from_joint_angular_concentration_has_bounded_marked_mass
