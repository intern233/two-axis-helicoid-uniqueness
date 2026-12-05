import TwoAxisHelicoid.PaperTheActualFrameOfEveryAdmissibleCapturedOriginalSpiralHasInjectivePolarHeightCoordinatesOnItsFullMacroscopicOpenTurnGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix Manifold
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
theorem the_complete_height_fiber_between_specified_turns_of_a_captured_disk_spiral_parametrizes_all_of_its_interleaving_material_components_at_every_radius_and_phase
    {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y:M→Fin 3→ℝ}{V:Set M}{t β s R C₂ C₃ ε:ℝ}{n:ℕ}
    (d:ThinSlabVerticalDisk M Y V t β){p:M}(g:ThinSlabPairGraph d p s R n ε C₂ C₃)
    (band:GenuineOriginalTurnGapGeometry d g)(sp:0<s)(turns:24≤n)(big:8≤C₂)(room:8*C₂*100*s<R):
    let Z:=fun q=>band.frame (Y q-Y p)
    let u:=fun x:ℝ×ℝ=>band.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
    let rin:=(3/4:ℝ)*s
    let rout:=(7/24:ℝ)*R/C₂
    let low:=g.α+Real.pi/2
    let high:=g.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2
    let strip:=otherHalfBandStrip rin rout low high
    let gap:=otherHalfBandSpace rin rout low high u
    let E:=gap∩Z '' V
    let comp:=(fun w=>connectedComponentIn E w) '' E
    let F:=fun x:ℝ×ℝ=>{b:ℝ|u (x.1,x.2+2*Real.pi)<b ∧ b<u x ∧ otherHalfBandMap (x.1,x.2,b)∈Z '' V}
    ∀x∈strip,∃e:F x ≃ comp,∀b:F x,(e b).val=connectedComponentIn E (otherHalfBandMap (x.1,x.2,b.val)):=by
  classical
  intro Z u rin rout low high strip gap E comp F x xs
  let m:=fun b:ℝ=>otherHalfBandMap (x.1,x.2,b)
  let C:=fun b:ℝ=>connectedComponentIn E (m b)
  let coords:=otherHalfBandCoordSet rin rout low high u
  have unique:InjOn otherHalfBandMap coords:=polar_radius_angle_and_material_height_are_jointly_unique_in_the_full_normalized_open_turn_gap_of_every_genuine_captured_disk_spiral d g band sp turns big room
  have member(b:F x):m b.val∈E:=⟨⟨_,⟨xs.1,xs.2,b.property.1,b.property.2.1⟩,rfl⟩,b.property.2.2⟩
  let f:=fun b:F x=>(⟨C b.val,⟨m b.val,member b,rfl⟩⟩:comp)
  have geom(w:Fin 3→ℝ)(we:w∈E):∃h:ℝ×ℝ→ℝ,(∀z∈strip,u (z.1,z.2+2*Real.pi)<h z ∧ h z<u z) ∧
      connectedComponentIn E w=otherHalfStripGraph rin rout low high h:=by
    obtain ⟨q,qv,eq⟩:=we.2
    obtain ⟨_,h,_,between,equal⟩:=band.interior.2 q qv (show Z q∈gap from eq ▸ we.1)
    exact ⟨h,between,eq ▸ equal⟩
  have ij:Injective f:=by
    intro a b eq
    have same:C a.val=C b.val:=congrArg Subtype.val eq
    obtain ⟨h,between,hc⟩:=geom _ (member a)
    have one(k:F x)(inC:m k.val∈C a.val):k.val=h x:=by
      change m k.val∈connectedComponentIn E (m a.val) at inC
      rw [hc] at inC
      obtain ⟨z,zs,mz⟩:=inC
      have cc:(z.1,z.2,h z)∈coords:=⟨zs.1,zs.2,(between z zs).1,(between z zs).2⟩
      have dd:(x.1,x.2,k.val)∈coords:=⟨xs.1,xs.2,k.property.1,k.property.2.1⟩
      have ids:=unique cc dd mz
      have xy:z=x:=Prod.ext (congrArg (fun r:ℝ×ℝ×ℝ=>r.1) ids) (congrArg (fun r:ℝ×ℝ×ℝ=>r.2.1) ids)
      exact (congrArg (fun r:ℝ×ℝ×ℝ=>r.2.2) ids).symm.trans (congrArg h xy)
    apply Subtype.ext
    exact (one a (mem_connectedComponentIn (member a))).trans (one b (same ▸ mem_connectedComponentIn (member b))).symm
  have onto:Surjective f:=by
    rintro ⟨T,y,ye,rfl⟩
    obtain ⟨h,between,hc⟩:=geom y ye
    have mc:m (h x)∈connectedComponentIn E y:=hc ▸ ⟨x,xs,rfl⟩
    have inE:=connectedComponentIn_subset E y mc
    let b:F x:=⟨h x,(between x xs).1,(between x xs).2,inE.2⟩
    refine ⟨b,Subtype.ext ?_⟩
    exact (connectedComponentIn_eq mc).symm
  exact ⟨Equiv.ofBijective f ⟨ij,onto⟩,fun _=>rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_complete_height_fiber_between_specified_turns_of_a_captured_disk_spiral_parametrizes_all_of_its_interleaving_material_components_at_every_radius_and_phase
