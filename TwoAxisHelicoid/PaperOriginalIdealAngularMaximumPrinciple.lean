import TwoAxisHelicoid.PaperAngularConcentrationRejectsSpatialTest
import TwoAxisHelicoid.PaperLocalizeStrictTwoPlaneContact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology MeasureTheory InnerProductSpace Metric
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
/-- Every labelled physical concentration set of the original annular
blowdown satisfies the upper two-plane maximum principle away from zero. -/
theorem original_ideal_angular_concentration_two_plane_maximum_principle
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (pos:∀i,0<a i) (shr:Tendsto a (l:Filter ℕ) (𝓝 0))
    (u:ℂ) (x:E3) :
    let T:=fun V:Set ℂ=>{p:s.carrier|j p∈d.source ∧ d (j p)∈V}
    let Z:Set E3:={y|∀V∈𝓝 u,y∈areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ)}
    x∈Z→x≠0→¬HasStrictTwoPlaneMaximum Z x:=by
  intro T Z xz xo contact
  have closed:IsClosed Z:=by
    have e:Z=⋂V:Set ℂ,⋂(_h:V∈𝓝 u),areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ):=by
      ext y;simp [Z]
    rw [e]
    exact isClosed_iInter fun V=>isClosed_iInter fun _=>areaConcentrationSet_closed _ _
  obtain ⟨ψ,sm,cp,zero,K,kc,miss,U,op,xu,c,cpos,hi,low⟩:=localize_strict_two_plane_contact closed xo contact
  obtain ⟨y,hk,hz⟩:=original_ideal_angular_concentration_rejects_localized_trace_test s hs j jp normal hS d hd
    core target lim pos shr u x ψ sm cp zero K kc op xu cpos hi low xz
  exact Set.disjoint_left.mp miss hk hz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_ideal_angular_concentration_two_plane_maximum_principle
