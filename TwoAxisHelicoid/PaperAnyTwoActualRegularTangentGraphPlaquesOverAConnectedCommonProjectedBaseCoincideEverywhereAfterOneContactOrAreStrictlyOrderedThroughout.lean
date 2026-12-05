import TwoAxisHelicoid.PaperAllActualRegularPrimaryLeavesNearEachRegularPointAdmitGenuinelyProjectedPlaquesOverOneTangentPlaneWithOneRadiusAndArbitrarilySmallHeightSlope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace ActualTangentGraphPlaque
variable {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    {A:BlowdownRegularAtlas s a l S L}{n:E3}{un:‖n‖=1}{B U:Set ℂ}{x y:E3}

def restrictTo (G:ActualTangentGraphPlaque A n un B x)(sub:U⊆B):ActualTangentGraphPlaque A n un U x:=
  { G with sectionMap:= ⟨fun u=>G.sectionMap ⟨u.val,sub u.property⟩,G.sectionMap.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩,
           interior:=fun z=>G.interior ⟨z.val,sub z.property⟩,inverse:=fun z=>G.inverse ⟨z.val,sub z.property⟩ }

@[simp] theorem restrictTo_space (G:ActualTangentGraphPlaque A n un B x)(sub:U⊆B)(u:U):(G.restrictTo sub).space u=G.space ⟨u.val,sub u.property⟩:=rfl

theorem space_mem_leaf (G:ActualTangentGraphPlaque A n un B x)(z:B):G.space z∈A.leaf x:=G.member _ (G.interior z)

theorem continuous_space (G:ActualTangentGraphPlaque A n un B x):Continuous G.space:=by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact coordinateToEuclidean.continuous.continuousAt.comp ((G.patch.analytic _ (ball_subset_ball G.small.le (G.interior z))).continuousAt.comp G.sectionMap.continuous.continuousAt)

theorem equal_near_every_contact (G:ActualTangentGraphPlaque A n un B x)(J:ActualTangentGraphPlaque A n un B y)
    {z:B}(eq:G.space z=J.space z):∀ᶠ u in 𝓝 z,G.space u=J.space u:=by
  have same:G.patch.position (G.sectionMap z)=J.patch.position (J.sectionMap z):=surfaceCartesianEquiv.symm.injective eq
  obtain ⟨U,V,ou,_,zu,_,_,sv,_,_,images⟩:=G.patch.compatible A.positive J.patch
    (ball_subset_ball G.small.le (G.interior z)) (ball_subset_ball J.small.le (J.interior z)) same
    (isOpen_ball.mem_nhds (G.interior z)) (isOpen_ball.mem_nhds (J.interior z))
  filter_upwards [G.sectionMap.continuous.continuousAt (ou.mem_nhds zu)] with u hu
  have image:G.patch.position (G.sectionMap u)∈J.patch.position '' V:=images ▸ ⟨G.sectionMap u,hu,rfl⟩
  obtain ⟨v,vV,veq⟩:=image
  have eqp:v=J.sectionMap u:=J.injective (sv vV) (J.interior u) (by
    change concentrationPlaneProjection un (coordinateToEuclidean (J.patch.position v))=concentrationPlaneProjection un (J.space u)
    rw [veq,G.inverse u]
    exact (J.inverse u).symm)
  exact (congrArg coordinateToEuclidean (eqp ▸ veq)).symm

theorem equal_everywhere_of_contact [PreconnectedSpace B] (G:ActualTangentGraphPlaque A n un B x)(J:ActualTangentGraphPlaque A n un B y)
    {z:B}(eq:G.space z=J.space z):∀u,G.space u=J.space u:=by
  let Z: Set B:={u|G.space u=J.space u}
  have cl:IsClosed Z:=isClosed_eq G.continuous_space J.continuous_space
  have op:IsOpen Z:=isOpen_iff_mem_nhds.mpr fun _ hz=>G.equal_near_every_contact J hz
  have eqU:Z=univ:=(isClopen_iff.mp ⟨cl,op⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨z,eq⟩)
  exact fun u=>show u∈Z from eqU ▸ mem_univ u

theorem equal_space_of_equal_height (G:ActualTangentGraphPlaque A n un B x)(J:ActualTangentGraphPlaque A n un B y)
    {z:B}(eq:inner ℝ n (G.space z)=inner ℝ n (J.space z)):G.space z=J.space z:=by
  apply dist_le_zero.mp
  have t:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference un (G.space z) (J.space z)
  have g:concentrationPlaneProjection un (G.space z)=z.val:=G.inverse _
  have j:concentrationPlaneProjection un (J.space z)=z.val:=J.inverse _
  simpa only [g,j,dist_self,eq,sub_self,abs_zero,add_zero] using t

theorem strictly_ordered_throughout_of_order_at_one_point [PreconnectedSpace B] (G:ActualTangentGraphPlaque A n un B x)(J:ActualTangentGraphPlaque A n un B y)
    {z:B}(ord:inner ℝ n (G.space z) < inner ℝ n (J.space z)):∀u,inner ℝ n (G.space u) < inner ℝ n (J.space u):=by
  intro u
  by_contra! rev
  obtain ⟨v,eq⟩:=intermediate_value_univ₂ ((innerSL ℝ n).continuous.comp G.continuous_space) ((innerSL ℝ n).continuous.comp J.continuous_space) ord.le rev
  have same:=G.equal_everywhere_of_contact J (G.equal_space_of_equal_height J eq) z
  exact ord.ne (congrArg (inner ℝ n) same)
end ActualTangentGraphPlaque
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualTangentGraphPlaque.strictly_ordered_throughout_of_order_at_one_point
#print axioms TwoAxisHelicoid.Paper.ActualTangentGraphPlaque.equal_everywhere_of_contact
