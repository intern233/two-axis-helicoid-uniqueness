import TwoAxisHelicoid.PaperDistinguishedSphereLinkLengthBlowup
import TwoAxisHelicoid.PaperPrescribedNoFillRoundCollar
import TwoAxisHelicoid.PaperDistinguishedSphereLinkReadsEveryIdealAngle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Function Filter Topology
open scoped Topology ContDiff Manifold ENNReal NNReal unitInterval
/-- Failure to fill the prescribed original conformal structure makes every
traversal of the genuine central spherical link arbitrarily long after
rescaling along any sequence whose nonzero points are regular. -/
theorem raw_nonfillable_original_ball_links_have_divergent_length
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Filter ℕ} (pos:∀i,0<a i) (shr:Tendsto a l (𝓝 0))
    (regular:∀x:E3,x≠0→∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in l,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)

    (corePoint:s.carrier) (B:ℝ≥0):∀ᶠ i in l,∀b:ℝ,(1:ℝ)/2≤a i*b→a i*b≤2→∀γ:C(unitInterval,s.carrier),
      range γ=frontier (connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 b) corePoint) →
      (B:ℝ≥0∞)<eVariationOn ((fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)) ∘ γ) univ:=by
  let _:=S
  have emb:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q).val=coordinateToEuclidean (s.position q):=rfl
  obtain ⟨d,r,R,rp,rr,hd,core,target,lim,esc⟩:=
    raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  let e:=j.toOpenPartialHomeomorph.trans d
  have es:e.source=j ⁻¹' d.source:=by ext p;simp [e]
  have et:e.target=d.target:=by ext z;simp [e]
  have compactE:IsCompact e.sourceᶜ:=by
    rw [es,←preimage_compl]
    exact j.isProperMap.isCompact_preimage core
  have escape(K:Set s.carrier)(ck:IsCompact K):∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→e.symm z∉K:=by
    obtain ⟨t,rt,out⟩:=esc (j '' K) (ck.image j.continuous)
    refine ⟨t,rt,fun z rz zt inz=>out z rz zt ?_⟩
    exact ⟨e.symm z,inz,j.apply_symm_apply _⟩
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨b,posb,reads⟩:=distinguished_original_ball_frontier_reads_all_ideal_angles
    (coordinateToEuclidean ∘ s.position) emb.isProperMap corePoint e rp rr compactE (et.trans target) escape
  exact distinguished_ball_links_reading_ideal_angles_have_divergent_length s hs j jp normal hS d hd core rp target lim pos shr regular
    corePoint posb (fun b big=>(reads b big).2) B
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonfillable_original_ball_links_have_divergent_length
