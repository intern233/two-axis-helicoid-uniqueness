import TwoAxisHelicoid.PaperFiniteComponentCountsTransferAcrossTwoGluedPhysicalHalfPlaneParametrizations
import TwoAxisHelicoid.PaperTwoActualParametrizedMaterialHalfStripsWithACommonEdgeHaveAGenuineContinuousDouble
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology unitInterval

/-- A signed region avoiding the actual seam is covered by the images
of the corresponding interiors of the two original polar sheets.  The
finite global nodal-domain count passes to the entire doubled interior. -/
theorem a_doubled_true_polar_strip_has_finitely_many_components_for_each_sign_avoiding_its_seam
    {Z:Type*}{B:ℝ}(f g G:unitInterval×Ici B→Z)(S:Z→Prop)
    (glue:∀(t:unitInterval)(r:Ici B),G (materialLowerHalfAngle t,r)=f (t,r) ∧ G (materialUpperHalfAngle t,r)=g (t,r))
    (seam:∀r:Ici B,¬S (f (1,r))):
    let D:=fun h:unitInterval×Ici B→Z=>{w|S (h w)}∩openMaterialPolarStrip B
    (connectedComponentIn (D f) '' D f).Finite→(connectedComponentIn (D g) '' D g).Finite→
    (connectedComponentIn (D G) '' D G).Finite:=by
  intro D left right
  let j:=fun w:unitInterval×Ici B=>(materialLowerHalfAngle w.1,w.2)
  let k:=fun w:unitInterval×Ici B=>(materialUpperHalfAngle w.1,w.2)
  have cj:Continuous j:=(material_half_angles_are_continuous.1.comp continuous_fst).prodMk continuous_snd
  have ck:Continuous k:=(material_half_angles_are_continuous.2.comp continuous_fst).prodMk continuous_snd
  have equal:D G=j '' D f ∪ k '' D g:=by
    ext w
    obtain ⟨t,r⟩:=w
    constructor
    · rintro ⟨hit,low,high,rp⟩
      rcases the_two_halves_split_every_interior_material_angle t low high with ⟨u,up,ud,uang⟩|eq|⟨u,up,ud,uang⟩
      · subst t
        exact Or.inl ⟨(u,r),⟨Eq.mp (congrArg S (glue u r).1) hit,up,ud,rp⟩,rfl⟩
      · subst t;exact (seam r (Eq.mp (congrArg S (glue 1 r).1) hit)).elim
      · subst t
        exact Or.inr ⟨(u,r),⟨Eq.mp (congrArg S (glue u r).2) hit,up,ud,rp⟩,rfl⟩
    · rintro (⟨⟨u,q⟩,⟨hit,up,ud,rp⟩,eq⟩|⟨⟨u,q⟩,⟨hit,up,ud,rp⟩,eq⟩)
      · obtain ⟨rfl,rfl⟩:materialLowerHalfAngle u=t ∧ q=r:=Prod.mk.inj eq
        refine ⟨Eq.mpr (congrArg S (glue u q).1) hit,?_,?_,rp⟩
        · change 0<(u:ℝ)/2;linarith
        · change (u:ℝ)/2<1;linarith
      · obtain ⟨rfl,rfl⟩:materialUpperHalfAngle u=t ∧ q=r:=Prod.mk.inj eq
        refine ⟨Eq.mpr (congrArg S (glue u q).2) hit,?_,?_,rp⟩
        · change 0<(1+(u:ℝ))/2;linarith
        · change (1+(u:ℝ))/2<1;linarith
  rw [equal]
  exact finitely_many_components_in_two_material_parameters_bound_the_components_of_their_union j k (D f) (D g) cj.continuousOn ck.continuousOn left right
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_doubled_true_polar_strip_has_finitely_many_components_for_each_sign_avoiding_its_seam
