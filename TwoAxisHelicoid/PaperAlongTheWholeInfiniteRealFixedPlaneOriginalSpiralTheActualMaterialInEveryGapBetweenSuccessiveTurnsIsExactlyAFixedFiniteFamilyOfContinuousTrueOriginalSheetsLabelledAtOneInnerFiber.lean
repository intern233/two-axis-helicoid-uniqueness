import TwoAxisHelicoid.PaperOnAnySimplyConnectedRadialOrAngularFamilyInsideTheTrueFarEquatorialConeEveryOriginalMaterialSheetBetweenTwoGenuineOrderedTracksExtendsGloballyAndTheirExactPhysicalRanksNeverChange
import Mathlib.Analysis.Convex.Contractible
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- The finite set of genuine inner material labels exhausts the open
inter-turn region at all radii and phases of this very infinite spiral. -/
theorem one_fixed_inner_fiber_labels_all_intermediate_original_material_between_adjacent_turns_of_a_true_infinite_equatorial_spiral_everywhere_on_its_whole_semiinfinite_polar_rectangle
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    ∃η>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∀B:ℝ,∀bp:0≤B,
    let Q:=Ici (1:ℝ) × Icc (0:ℝ) B
    let o:Q:=(⟨(1:ℝ),show (1:ℝ)≤1 from le_rfl⟩,⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl,bp⟩)
    let T:=Icc (0:ℝ) (B+1)
    let Y:=fun p:s.carrier=>a • X p
    let H:=fun p:s.carrier=>inner ℝ (Y p) m
    ∀F:C(Ici (1:ℝ) × T,s.carrier),
    let l:=fun q:Q=>F (q.1,⟨q.2.val,q.2.property.1,by linarith only [q.2.property.2]⟩)
    let u:=fun q:Q=>F (q.1,⟨q.2.val+1,by linarith only [q.2.property.1],by linarith only [q.2.property.2]⟩)
    let γ:=fun q:Q=>q.1.val • orientationRay (q.2.val:OrientationCircle)
    let E:=fun q:Q=>{p:s.carrier|P (Y p)=γ q ∧ H p∈Ioo (min (H (l q)) (H (u q))) (max (H (l q)) (H (u q)))}
    (∀r t,P (Y (F (r,t)))=r.val • orientationRay (t.val:OrientationCircle) ∧ |H (F (r,t))|≤8*η*r.val) →
    ((∀q,H (l q)<H (u q)) ∨ (∀q,H (u q)<H (l q))) →
    (E o).Finite ∧ ∃G:Fin (Nat.card (E o))→C(Q,s.carrier),
      (∀q,StrictMono (fun i=>H (G i q))) ∧ ∀q,range (fun i=>G i q)=E q:=by
  intro X P
  obtain ⟨η,ηp,δ,δp,all⟩:=in_the_true_far_equatorial_cone_every_actual_sheet_between_two_ordered_original_material_families_over_a_simply_connected_base_is_one_of_finitely_many_exhaustive_global_strictly_ordered_material_lifts s normal mu fixed
  refine ⟨η,ηp,δ,δp,?_⟩
  intro a ab B bp Q o T Y H F l u γ E field order
  let _ : ContractibleSpace (Ici (1:ℝ)):=(convex_Ici (1:ℝ)).contractibleSpace ⟨(1:ℝ),show (1:ℝ)≤1 from le_rfl⟩
  let _ : ContractibleSpace (Icc (0:ℝ) B):=(convex_Icc (0:ℝ) B).contractibleSpace ⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl,bp⟩
  let _ : LocallyPathConnectedSpace (Ici (1:ℝ)):=(convex_Ici (1:ℝ)).locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace (Icc (0:ℝ) B):=(convex_Icc (0:ℝ) B).locallyPathConnectedSpace
  let low:C(Q,s.carrier):=⟨l,F.continuous.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))⟩
  let high:C(Q,s.carrier):=⟨u,F.continuous.comp (continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).add continuous_const).subtype_mk _))⟩
  have rayC:Continuous (fun t:ℝ=>orientationRay (t:OrientationCircle)):=orientationRay_continuous.comp (by fun_prop)
  let base:C(Q,ℂ):=⟨γ,(continuous_subtype_val.comp continuous_fst).smul (rayC.comp (continuous_subtype_val.comp continuous_snd))⟩
  have rad(q:Q):‖base q‖=q.1.val:=by change ‖q.1.val • orientationRay _‖=q.1.val;rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans q.1.property),orientationRay_norm,mul_one]
  have data(q:Q):1≤‖base q‖ ∧ P (Y (low q))=base q ∧ P (Y (high q))=base q ∧ |H (low q)|≤8*η*‖base q‖ ∧ |H (high q)|≤8*η*‖base q‖:=by
    rw [rad]
    let y:T:=⟨q.2.val,q.2.property.1,by linarith only [q.2.property.2]⟩
    let z:T:=⟨q.2.val+1,by linarith only [q.2.property.1],by linarith only [q.2.property.2]⟩
    refine ⟨q.1.property,(field q.1 y).1,?_,(field q.1 y).2,(field q.1 z).2⟩
    change P (Y (F (q.1,z)))=γ q
    rw [(field q.1 z).1]
    change q.1.val • orientationRay ((q.2.val+1:ℝ):OrientationCircle)=q.1.val • orientationRay (q.2.val:OrientationCircle)
    rw [AddCircle.coe_add_period]
  let Cert:=fun (sets:Q→Set s.carrier)=>(sets o).Finite ∧ ∃G:Fin (Nat.card (sets o))→C(Q,s.carrier),(∀q,StrictMono (fun i=>H (G i q))) ∧ ∀q,range (fun i=>G i q)=sets q
  change Cert E
  rcases order with up|down
  · have good:=all a ab o base low high (fun q=>⟨(data q).1,(data q).2.1,(data q).2.2.1,up q,(data q).2.2.2⟩)
    have same:E=fun q=>{p:s.carrier|P (Y p)=base q ∧ H p∈Ioo (H (low q)) (H (high q))}:=by funext q;dsimp only [E];rw [min_eq_left (up q).le,max_eq_right (up q).le];rfl
    exact (congrArg Cert same).mpr good
  · have good:=all a ab o base high low (fun q=>⟨(data q).1,(data q).2.2.1,(data q).2.1,down q,(data q).2.2.2.2,(data q).2.2.2.1⟩)
    have same:E=fun q=>{p:s.carrier|P (Y p)=base q ∧ H p∈Ioo (H (high q)) (H (low q))}:=by funext q;dsimp only [E];rw [min_eq_right (down q).le,max_eq_left (down q).le];rfl
    exact (congrArg Cert same).mpr good
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_fixed_inner_fiber_labels_all_intermediate_original_material_between_adjacent_turns_of_a_true_infinite_equatorial_spiral_everywhere_on_its_whole_semiinfinite_polar_rectangle
