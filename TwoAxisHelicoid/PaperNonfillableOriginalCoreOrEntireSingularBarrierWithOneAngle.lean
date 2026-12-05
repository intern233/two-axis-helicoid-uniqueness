import TwoAxisHelicoid.PaperExhaustingDetachedPlaneHasOneFixedIdealBoundaryPoint
import TwoAxisHelicoid.PaperOriginalCoreOrTrueFlatBarriersAcrossTheSingularOrigin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- For a nonfillable original punctured torus the noncore alternative
produces a complete limiting barrier, through the raw singular origin,
carrying a single actual ideal label on all expanding inner disks. -/
theorem nonfillable_original_core_or_true_exhausting_flat_plane_with_one_fixed_ideal_angle
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(core:s.carrier){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    let X:=coordinateToEuclidean ∘ s.position
    letI:=S
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
      ∃(j:s.carrier≃ₜM)(d:OpenPartialHomeomorph M ℂ)(r R:ℝ)(n:E3)(a:ℕ→ℝ),
        (∀q,(j q:E3)=X q) ∧ 0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧ IsCompact d.sourceᶜ ∧
        d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧ Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r) ∧
        ‖n‖=1 ∧ (∀k,0<a k) ∧ Tendsto a atTop (𝓝 0) ∧
        ∃B:OneSidedCentralRawBlowdown s a n,(∃σ>0,∀z∈B.P,inner ℝ z n≤ -σ*‖z‖) ∧
          (∀x:E3,x≠0→inner ℝ x n=0→x∈B.L\B.P ∧ B.atlas.leaf x={y:E3|inner ℝ y n=0}\{0}) ∧
          Nonempty (ExhaustingDetachedPlaneWithIdealLabel (fun i q=>a i • X q) (N ∘ X) (d ∘ j) core n r):=by
  intro X
  let _:=S
  rcases original_core_connectivity_or_one_sided_central_material_blowdown s core with yes|⟨n,b,un,bp,shr,collapse,detached,_,curv⟩
  · exact Or.inl yes
  right
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=X q:=rfl
  have ns:IsGeometricUnitNormalField s.image N:=hs ▸ normal
  have hm:IsEmbeddedMinimalPuncturedTorus M:=⟨s,hs⟩
  obtain ⟨d,r,R,rp,rr,hd,compact,target,lim,_⟩:=raw_nonfillable_surface_has_finite_modulus_collar hm hS no
  obtain ⟨f,inc,⟨B⟩⟩:=extract_one_sided_central_raw_blowdown s core b bp shr un collapse detached curv
  let a:=b ∘ f
  have ap(i):0<a i:=bp _
  have sh:Tendsto a atTop (𝓝 0):=shr.comp inc.tendsto_atTop
  obtain ⟨cone,_,truePlane⟩:=B.singular_cone_and_entire_punctured_central_leaf sh
  have all:=full_sequence_physical_gauss_near_compact_punctured_upper_halfspace s core ns b bp shr un collapse detached curv
  have disks:=detached_marks_at_the_origin_give_genuine_whole_material_disks s core ns b bp shr (detached 0 (inner_zero_left _))
  have unit:∀w:s.carrier,‖N (X w)‖=1:=fun w=>ns.unit _ ⟨_,rfl⟩
  have aligned:=detached_material_disks_across_origin_align_with_fixed_flat_plane (fun i w=>b i • X w) (N ∘ X) core unit all disks
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  have tail(A δ:ℝ)(aa:0<A)(dp:0<δ):
      ∀ᶠ i:ℕ in atTop,∀q:s.carrier,q∉connectedComponentIn ((fun p=>a i • X p) ⁻¹' ball 0 A) core→
        r<‖d (j q)‖ ∧ ‖d (j q)‖<r+δ:=by
    let D:=j.toOpenPartialHomeomorph.trans d
    have dom:D.source=j ⁻¹' d.source:=by ext w;simp [D]
    have trim:IsCompact D.sourceᶜ:=by rw [dom,←preimage_compl];exact j.isCompact_preimage.mpr compact
    have tar:D.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}:=by simpa [D,OpenPartialHomeomorph.trans_target] using target
    have atR:Tendsto (fun q:s.carrier=>‖D q‖) (cocompact s.carrier) (𝓝 r):=lim.comp j.map_cocompact.le
    have good:=all_detached_marks_lie_in_arbitrarily_thin_round_collars X emb.continuous core D trim tar atR a ap sh aa dp
    exact good.mono fun _ row q miss=>(row q miss).2
  refine ⟨j,d,r,R,n,a,jp,rp,rr,hd,compact,target,lim,un,ap,sh,B,cone,truePlane,?_⟩
  apply select_exhausting_true_detached_plane_with_a_single_fixed_ideal_angle
    (fun i q=>a i • X q) (N ∘ X) (d ∘ j) core n (fun A T ε ep=>inc.tendsto_atTop.eventually (aligned A T ε ep)) tail
  exact fun A η big small=>detached_central_material_barriers_have_uniformly_one_round_end_angle s hs j jp normal hS d hd compact rp target lim core a ap sh big small
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonfillable_original_core_or_true_exhausting_flat_plane_with_one_fixed_ideal_angle

