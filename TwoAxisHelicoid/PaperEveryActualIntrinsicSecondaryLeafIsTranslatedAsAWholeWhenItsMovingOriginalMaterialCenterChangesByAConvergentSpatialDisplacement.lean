import TwoAxisHelicoid.PaperChangingTheMovingOriginOfOneGenuineZoomTranslatesItsWholeMaterialTraceAndActualAreaConcentrationSetByTheExactLimitingDisplacement
import TwoAxisHelicoid.PaperTheEntireTrueSecondaryCurvatureSingularSetAndEachSingularHeightTranslateWithAConvergingChangeOfTheActualOriginalMaterialCenter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology
/-- Every actual leaf path in a moving-centered atlas gives a path in the
translated original atlas on the very same filter. In particular, this
does not require any isolation or finite area of the leaf. -/
theorem changing_the_original_material_origin_by_a_converging_vector_translates_every_genuine_secondary_leaf_relation
    {s:PaperSurface}{q p:ℕ→s.carrier}{a t:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    (ap:∀i,0<a i)(tp:∀i,0<t i){o:E3}:
    let b:=fun i=>a i/t i
    let A:=trueSecondaryLeafAtlas s q a t l finer ap tp
    let B:=trueSecondaryLeafAtlas s p a t l finer ap tp
    Tendsto (fun i=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) (p i))) (l:Filter ℕ) (𝓝 o) →
    ∀x y:E3,y∈A.leaf x → y-o∈B.leaf (x-o):=by
  intro b A B lim
  have raw:Tendsto (fun i=>centeredCurvatureDilation s.position (q i) (b i) (p i)) (l:Filter ℕ) (𝓝 (surfaceCartesianEquiv o)):=by
    exact (surfaceCartesianEquiv.continuous.continuousAt.tendsto.comp lim).congr (fun i=>surfaceCartesianEquiv.apply_symm_apply _)
  have reg(x:E3)(xr:x∈secondaryMaterialTrace s q b l\secondaryMaterialSingularSet s q a t l):
      x-o∈secondaryMaterialTrace s p b l\secondaryMaterialSingularSet s p a t l:=
    ⟨(subtracting_a_converging_moving_original_center_transports_true_material_and_area_concentration_marks lim).1 x xr.1,fun zs=>xr.2 ((changing_the_original_secondary_material_origin_by_a_converging_vector_translates_its_whole_true_curvature_singular_set lim x).mpr zs)⟩
  intro x y rel
  change A.leafRel x y at rel
  induction rel with
  | rel x y step=>
    obtain ⟨xr,_,r,rp,rb,regular,z,iz,id⟩:=step
    let P:=A.patches x xr
    let G:=P.disk.recenterAtMovingOriginalMark p raw
    have shift(u:ℂ):coordinateToEuclidean (G.position u)=coordinateToEuclidean (P.disk.position u)-o:=by
      change coordinateToEuclidean (P.disk.position u-surfaceCartesianEquiv o)=_
      rw [map_sub,surfaceEuclidean_toCartesian]
    have center:coordinateToEuclidean (G.position 0)=x-o:=(shift 0).trans (congrArg (fun v:E3=>v-o) P.atCenter)
    let Q:SecondaryRegularPatch s p b l (secondaryMaterialTrace s p b l) (x-o):=⟨G,P.reparam,P.maps,center,G.position_mem_secondaryMaterialTrace⟩
    have matchValue(u:ℂ):coordinateToEuclidean (Q.position u)=coordinateToEuclidean (P.position u)-o:=shift (P.reparam u)
    have stay:=B.leaf_patch_connected_stays_in_leaf (B.mem_leaf_self (x-o)) Q isOpen_ball (convex_ball (0:ℂ) r).isPreconnected (mem_ball_self rp) (ball_subset_ball rb) (fun u hu=>matchValue u ▸ reg _ (regular u hu))
    exact (show coordinateToEuclidean (Q.position z)=y-o from (matchValue z).trans (congrArg (fun v:E3=>v-o) id)) ▸ stay z iz
  | refl x=>exact B.mem_leaf_self _
  | symm x y _ ih=>exact Relation.EqvGen.symm (x-o) (y-o) ih
  | trans x y z _ _ ih jh=>exact Relation.EqvGen.trans (x-o) (y-o) (z-o) ih jh
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.changing_the_original_material_origin_by_a_converging_vector_translates_every_genuine_secondary_leaf_relation
