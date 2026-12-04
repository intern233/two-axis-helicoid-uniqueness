import TwoAxisHelicoid.PaperCutLeafGlobalAngle

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped RealInnerProductSpace Topology

def chooseTraversal (b:Bool) : C(unitInterval,unitInterval) :=
  if b then ⟨unitInterval.symm,unitInterval.continuous_symm⟩ else ContinuousMap.id _

def traversalDegree (b:Bool) : ℝ := if b then -1 else 1

theorem traversalDegree_ne_zero (b:Bool):traversalDegree b≠0:=by cases b <;> norm_num [traversalDegree]

theorem chooseTraversal_affine (b:Bool) (t:unitInterval) :
    ((chooseTraversal b t:unitInterval):ℝ)=((chooseTraversal b 0:unitInterval):ℝ)+traversalDegree b*(t:ℝ):=by
  cases b <;> simp [chooseTraversal,traversalDegree,unitInterval.symm]; ring

theorem spatial_turn_angle_change {D:Set E3} (G:E3→ℝ) (cg:ContinuousOn G D)
    (P:E3→ℂ) (polar:∀v∈D,(G v:OrientationCircle)=planeOrientationDirection (P v))
    {R:ℝ} (rp:0<R) (b:Bool) (Y:C(unitInterval,E3)) (mem:∀t,Y t∈D)
    (project:∀t,P (Y t)= R • orientationRay (((chooseTraversal b t:unitInterval):ℝ):OrientationCircle)) :
    ∀t,G (Y t)=G (Y 0)+traversalDegree b*(t:ℝ) := by
  have mov:Continuous (G ∘ Y):=cg.comp_continuous Y.continuous mem
  let f:unitInterval→ℝ:=fun t=>(chooseTraversal b t:ℝ)
  have cf:Continuous f:=continuous_subtype_val.comp (chooseTraversal b).continuous
  have same(t:unitInterval):((G (Y t)):OrientationCircle)=(f t:OrientationCircle):=by
    rw [polar _ (mem t),project,planeOrientationDirection_scaled_ray rp]
  obtain ⟨n,diff⟩:=orientationCircle_lifts_difference mov cf same 0
  intro t
  have ht:=diff t
  have h0:=diff 0
  have move:=chooseTraversal_affine b t
  change G (Y t)=f t+n at ht
  change G (Y 0)=f 0+n at h0
  change f t=f 0+_ at move
  linarith

theorem cut_leaf_ambient_angle (X:ℂ→E3) (emb:Topology.IsEmbedding X)
    (m:E3) (axis:∀z:ℂ,X z∈range (fun t:ℝ=>t • m) ↔ z.im=0)
    (P:E3→ℂ) (cp:Continuous P) (ker:∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) :
    ∃ g:E3→ℝ,ContinuousOn g {v:E3 | v∈range X ∧ P v≠0} ∧
      ∀v,v∈range X → P v≠0 → (g v:OrientationCircle)=planeOrientationDirection (P v) := by
  classical
  let D:={v:E3 | v∈range X ∧ P v≠0}
  obtain ⟨F,spec⟩:=cut_straightened_leaf_has_global_angle X emb m axis P cp ker
  let g(v:E3):=if h:v∈D then F ⟨v,h⟩ else 0
  have fixed (z:D):g z=F z:=by simp [g,z.property]
  refine ⟨g,continuousOn_iff_continuous_domRestrict.mpr (F.continuous.congr (fun z=>(fixed z).symm)),?_⟩
  intro v hv nz
  rw [fixed ⟨v,hv,nz⟩]
  exact spec ⟨v,hv,nz⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spatial_turn_angle_change
#print axioms TwoAxisHelicoid.Paper.cut_leaf_ambient_angle
