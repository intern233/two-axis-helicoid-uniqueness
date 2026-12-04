import TwoAxisHelicoid.PaperSpinTreeMergedSphereBlock
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinTwoSphericalPieces
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y I J:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] (P:SpinTwoSphericalPieces Y I J)

theorem mergedBlock_core (F:SpinSphereDiffeomorphism) (agree:∀p∈P.seamB,(F:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] P.transition):
    (P.mergedBlock F agree).core=P.A.core ∪ F '' P.B.core:=by
  let AO:=P.A.otherHoles P.i
  let BO:=F '' P.B.otherHoles P.j
  let Ain:=P.A.openHole P.i
  let Aout:=((P.A.disk P.i).disk (P.A.cut P.i))ᶜ
  have ao:AO⊆Aout:=P.A.otherHoles_outside P.i
  have bo:BO⊆Ain:=by
    rintro _ ⟨z,h,rfl⟩
    change F z∈P.A.openHole P.i
    rw [←(P.swaps_sides agree).1];exact mem_image_of_mem F (P.B.otherHoles_outside P.j h)
  have dis:Disjoint Ain Aout:=Set.disjoint_left.mpr (fun _ h n=>n (image_mono ball_subset_closedBall h))
  have comp:F '' P.B.core=(Aout∪BO)ᶜ:=by
    rw [P.B.core_separate P.j,show F '' (P.B.openHole P.j∪P.B.otherHoles P.j)ᶜ=(F '' (P.B.openHole P.j∪P.B.otherHoles P.j))ᶜ from F.toEquiv.image_compl _,image_union,(P.swaps_sides agree).2]
  rw [SpinHoledSphere.core,P.mergedBlock_holes F agree,comp,P.A.core_separate P.i]
  change (AO∪BO)ᶜ=(Ain∪AO)ᶜ∪(Aout∪BO)ᶜ
  ext u;constructor
  · intro h
    by_cases inside:u∈Ain
    · exact Or.inr (fun o=>o.elim (fun outside=>Set.disjoint_left.mp dis inside outside) (fun insideB=>h (Or.inr insideB)))
    · exact Or.inl (fun o=>o.elim inside (fun insideA=>h (Or.inl insideA)))
  · rintro (h|h) (a|b)
    · exact h (Or.inr a)
    · exact h (Or.inl (bo b))
    · exact h (Or.inl (ao a))
    · exact h (Or.inr b)

theorem realize_merged_block [T2Space Y]:
    ∃ (L:SpinHoledSphere P.Remaining) (k:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞),L.core⊆k.target ∧
      spinSphericalPiece L k=P.leftPart∪P.rightPart ∧
      (∀a:{i:I //i≠P.i},spinSphericalPort L k (.inl a)=spinSphericalPort P.A P.c a.val) ∧
      (∀b:{j:J //j≠P.j},spinSphericalPort L k (.inr b)=spinSphericalPort P.B P.d b.val):=by
  obtain ⟨F,agree⟩:=P.extend_transition
  let L:=P.mergedBlock F agree
  let f:=P.d.trans F.toPartialDiffeomorph
  have compactA:IsCompact P.leftPart:=P.A.core_closed.isCompact.image_of_continuousOn (P.c.symm.toOpenPartialHomeomorph.continuousOn.mono P.leftTarget)
  have compactB:IsCompact P.rightPart:=P.B.core_closed.isCompact.image_of_continuousOn (P.d.symm.toOpenPartialHomeomorph.continuousOn.mono P.rightTarget)
  have fs:P.rightPart⊆f.source:=fun x h=>⟨P.right_src h,mem_univ _⟩
  obtain ⟨k,domain,_,_,ik,jk,map⟩:=spin_merge_physical_charts P.c f compactA compactB P.left_src fs
    (P.compatible_germs agree) (fun x hx z hz e=>P.extended_cross agree hx hz e)
  have fr:f '' P.rightPart=F '' P.B.core:=by rw [←P.image_right,image_image];rfl
  have core:k '' (P.leftPart∪P.rightPart)=L.core:=map.trans (by rw [P.image_left,fr];exact (P.mergedBlock_core F agree).symm)
  have tgt:L.core⊆k.target:=by rw [←core];rintro _ ⟨x,h,rfl⟩;exact k.map_source (domain h)
  have atA (z:SpinRiemannSphere) (zh:z∈P.A.core):k.symm z=P.c.symm z:=by
    have hit:P.c.symm z∈P.leftPart:=mem_image_of_mem P.c.symm zh
    have eq: P.c (P.c.symm z)=z:=P.c.right_inv (P.leftTarget zh)
    exact (congrArg k.symm eq).symm.trans (((ik _ hit).self_of_nhds).trans (congrArg P.c.symm eq))
  have atB (z:SpinRiemannSphere) (zh:z∈P.B.core):k.symm (F z)=P.d.symm z:=by
    have hit:P.d.symm z∈P.rightPart:=mem_image_of_mem P.d.symm zh
    have dh:P.d (P.d.symm z)=z:=P.d.right_inv (P.rightTarget zh)
    have eq:f (P.d.symm z)=F z:=congrArg F dh
    have inv:f.symm (f (P.d.symm z))=P.d.symm z:=f.left_inv (fs hit)
    exact (congrArg k.symm eq).symm.trans (((jk _ hit).self_of_nhds).trans inv)
  refine ⟨L,k,tgt,?_,?_,?_⟩
  · change k.symm '' L.core=_
    rw [←core,image_image]
    exact (Set.EqOn.image_eq (fun x h=>k.left_inv (domain h))).trans (image_id _)
  · intro a
    exact Set.EqOn.image_eq (fun x h=>atA x (P.A.circle_inside a h))
  · intro b
    have bd:L.circle (.inr b)=F '' P.B.circle b:=spinMovedDisk_circle F (P.B.disk b) (P.B.cut b)
    change k.symm '' L.circle (.inr b)=P.d.symm '' P.B.circle b
    rw [bd,image_image]
    exact Set.EqOn.image_eq (fun x h=>atB x (P.B.circle_inside b h))

end TwoAxisHelicoid.Paper.SpinTwoSphericalPieces
#print axioms TwoAxisHelicoid.Paper.SpinTwoSphericalPieces.realize_merged_block
