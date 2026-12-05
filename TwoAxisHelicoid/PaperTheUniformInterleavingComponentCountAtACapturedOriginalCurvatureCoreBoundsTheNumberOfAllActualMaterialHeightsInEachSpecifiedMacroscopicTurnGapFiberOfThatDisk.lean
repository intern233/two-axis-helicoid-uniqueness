import TwoAxisHelicoid.PaperTheActualFrameOfEveryAdmissibleCapturedOriginalSpiralHasInjectivePolarHeightCoordinatesOnItsFullMacroscopicOpenTurnGap
import TwoAxisHelicoid.PaperEachSampleNearANonzeroSingularityReachesACoreWithTwoOppositeMacroscopicSpiralsAndAUniformBoundOnAllItsInterleavingComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix Manifold
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
def OriginalSpiralGapFiberCount (s:PaperSurface)(a:ℝ)(q:s.carrier)(ℓ:ℝ)(n:ℕ)(σ M:ℝ):Prop:=
  ∀{V:Set s.carrier}{t β R C₁ C₂ C₃:ℝ}
    (d:ThinSlabVerticalDisk s.carrier (fun v=>a • s.position v-a • s.position q) V t β)
    (_:ThinSlabPairIII11 d C₁ 8 q ℓ),8≤C₂ → 8*C₂*100*ℓ<R →
    ∀(g:ThinSlabPairGraph d q ℓ R n σ C₂ C₃)(band:GenuineOriginalTurnGapGeometry d g),
    let Z:=fun v=>band.frame (a • s.position v-a • s.position q)
    let u:=fun x:ℝ×ℝ=>band.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
    let strip:=otherHalfBandStrip ((3/4:ℝ)*ℓ) ((7/24:ℝ)*R/C₂) (g.α+Real.pi/2)
      (g.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2)
    ∀x∈strip,∀{m:ℕ}(b:Fin m→ℝ),Injective b →
      (∀j,u (x.1,x.2+2*Real.pi)<b j ∧ b j<u x ∧ ∃p∈V,Z p=otherHalfBandMap (x.1,x.2,b j)) → (m:ℝ)≤M

theorem a_uniform_bound_on_all_interleaving_components_at_a_true_original_core_bounds_all_distinct_actual_material_heights_between_its_turns_on_every_macroscopic_ray
    {s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ:ℝ}{n:ℕ}{σ M:ℝ}(turns:24≤n)
    (count:OriginalSpiralGapComponentBound s a q ℓ n σ M):OriginalSpiralGapFiberCount s a q ℓ n σ M:=by
  intro V t β R C₁ C₂ C₃ d hp big room g band Z u strip x xs m b ib fiber
  let rin:=(3/4:ℝ)*ℓ
  let rout:=(7/24:ℝ)*R/C₂
  let low:=g.α+Real.pi/2
  let high:=g.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2
  let coords:=otherHalfBandCoordSet rin rout low high u
  let gap:=otherHalfBandSpace rin rout low high u
  have unique:InjOn otherHalfBandMap coords:=polar_radius_angle_and_material_height_are_jointly_unique_in_the_full_normalized_open_turn_gap_of_every_genuine_captured_disk_spiral d g band hp.s_pos turns big room
  choose p inp geom using fun j=>(fiber j).2.2
  have coord(j:Fin m):(x.1,x.2,b j)∈coords:=⟨xs.1,xs.2,(fiber j).1,(fiber j).2.1⟩
  have living(j:Fin m):p j∈V ∧ Z (p j)∈gap:=⟨inp j,⟨_,coord j,(geom j).symm⟩⟩
  apply count d hp big room g band p living
  intro i j ij connect
  have interior:=band.interior
  simp only [sub_self,sub_zero] at interior
  obtain ⟨_,f,_,between,comp⟩:=(interior.2 (p i) (inp i) (living i).2)
  change connectedComponentIn (gap∩Z '' V) (Z (p i))=otherHalfStripGraph rin rout low high f at comp
  have ci:Z (p i)∈connectedComponentIn (gap∩Z '' V) (Z (p i)):=mem_connectedComponentIn ⟨(living i).2,p i,inp i,rfl⟩
  have single(k:Fin m)(ck:Z (p k)∈connectedComponentIn (gap∩Z '' V) (Z (p i))):b k=f x:=by
    rw [comp] at ck
    obtain ⟨w,ws,wk⟩:=ck
    have theirs:(w.1,w.2,f w)∈coords:=⟨ws.1,ws.2,(between w ws).1,(between w ws).2⟩
    have eq:=unique theirs (coord k) (wk.trans (geom k))
    have first: w.1=x.1:=congrArg (fun z:ℝ×ℝ×ℝ=>z.1) eq
    have second:w.2=x.2:=congrArg (fun z:ℝ×ℝ×ℝ=>z.2.1) eq
    have height:f w=b k:=congrArg (fun z:ℝ×ℝ×ℝ=>z.2.2) eq
    exact height.symm.trans (congrArg f (Prod.ext first second))
  exact ij (ib ((single i ci).trans (single j connect).symm))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_uniform_bound_on_all_interleaving_components_at_a_true_original_core_bounds_all_distinct_actual_material_heights_between_its_turns_on_every_macroscopic_ray
