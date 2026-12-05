import TwoAxisHelicoid.PaperOppositeOrientationPersistsOnAWholeGenuineMacroscopicInterleavingSheetOfACapturedOriginalCurvatureCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- On the same original surface as the primary logarithmic multigraph,
the second sheet has a continuous material lift with the certified sign.
Its image is the full material component, and includes its selected anchor. -/
theorem the_second_oppositely_oriented_sheet_is_an_actual_continuous_material_parametrization_on_the_whole_strip
    {s:PaperSurface}{N:E3→E3}{a:ℝ}(ap:0<a){q:s.carrier}{ℓ L:ℝ}{n:ℕ}{ε:ℝ}
    (P:OppositelyOrientedOriginalInterleavingSheets s N a q ℓ L n ε) :
    let low:=P.first.α+Real.pi/2
    let high:=P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2
    let rin:=(3/4:ℝ)*ℓ
    let rout:=(7/12:ℝ)*L
    let u:ℝ×ℝ→ℝ:=fun x=>P.first.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
    let Z:=fun p=>P.first.T (a • s.position p-a • s.position q)
    let gap:=otherHalfBandSpace rin rout low high u
    let strip:=otherHalfBandStrip rin rout low high
    let X:=coordinateToEuclidean ∘ s.position
    let f:=fun p:s.carrier=>P.first.T (surfaceCartesianEquiv (N (X p))) 2
    let mark:=P.first.Ψ ((Real.log ℓ:ℂ)+((P.first.α+Real.pi:ℝ):ℂ)*I)
    let component:=connectedComponentIn (gap ∩ Z '' P.disk) (Z P.anchor)
    ∃ψ:ℝ×ℝ→s.carrier,ContinuousOn ψ strip ∧
      (∀x∈strip,ψ x∈P.disk ∧ Z (ψ x)=otherHalfBandMap (x.1,x.2,P.secondHeight x) ∧ f mark*f (ψ x)<0) ∧
      ψ '' strip=Z ⁻¹' component ∧ P.anchor∈ψ '' strip := by
  intro low high rin rout u Z gap strip X f mark component
  obtain ⟨inside,anchorGap,cv,_,image,opposed⟩:=P.data
  have emb:IsClosedEmbedding Z:=P.first.T.toHomeomorph.isClosedEmbedding.comp
    ((Homeomorph.subRight (a • s.position q)).isClosedEmbedding.comp ((Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp s.closedEmbedding))
  let γ:=fun x:ℝ×ℝ=>otherHalfBandMap (x.1,x.2,P.secondHeight x)
  have eqC : component=γ '' strip:=image
  have cγ:ContinuousOn γ strip:=otherHalfBandMap_continuous.comp_continuousOn
    (continuousOn_fst.prodMk (continuousOn_snd.prodMk cv))
  have sub:component⊆gap ∩ Z '' P.disk:=connectedComponentIn_subset _ _
  have incl(x:ℝ×ℝ)(hx:x∈strip):γ x∈component:=eqC.symm ▸ mem_image_of_mem _ hx
  let _ : Nonempty s.carrier:=⟨q⟩
  let ψ:=invFun Z ∘ γ
  have spec(x:ℝ×ℝ)(hx:x∈strip):ψ x∈P.disk ∧ Z (ψ x)=γ x:=by
    obtain ⟨v,vd,vz⟩:γ x∈Z '' P.disk:=(sub (incl x hx)).2
    have back:ψ x=v:=by dsimp only [ψ,Function.comp_apply];rw [←vz];exact leftInverse_invFun emb.injective v
    exact ⟨back.symm ▸ vd,back.symm ▸ vz⟩
  have lift : ContinuousOn ψ strip := emb.isEmbedding.isInducing.continuousOn_iff.mpr
    (cγ.congr fun x hx=>(spec x hx).2)
  have sur:ψ '' strip=Z ⁻¹' component:=by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      change Z (ψ x)∈component;rw [(spec x hx).2];exact incl x hx
    · intro hv
      change Z v∈component at hv
      rw [eqC] at hv
      obtain ⟨x,hx,eq⟩:=hv
      exact ⟨x,hx,emb.injective ((spec x hx).2.trans eq)⟩
  refine ⟨ψ,lift,?_,sur,?_⟩
  · intro x hx
    refine ⟨(spec x hx).1,(spec x hx).2,opposed _ ?_⟩
    change Z (ψ x)∈component;rw [(spec x hx).2];exact incl x hx
  · rw [sur];exact mem_connectedComponentIn ⟨anchorGap,P.anchor,inside,rfl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_second_oppositely_oriented_sheet_is_an_actual_continuous_material_parametrization_on_the_whole_strip

