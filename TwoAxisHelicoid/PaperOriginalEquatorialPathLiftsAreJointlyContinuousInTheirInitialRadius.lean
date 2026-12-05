import TwoAxisHelicoid.PaperAnyFixedEquatorialProjectedPathLiftsFromEveryHighRadiusMaterialSheet
import TwoAxisHelicoid.PaperArbitraryPointwiseChosenControlledLiftsGlueIntoOneOriginalMaterialFamily
import TwoAxisHelicoid.PaperLargeComparableEquatorialCylindersContainOnlyTransversePointsOfTheMaterialProjection
import TwoAxisHelicoid.PaperTheActualHorizontalProjectionIsALocalChartOnEveryTransverseMaterialSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
/-- The actual lifts of a fixed projected path, started on a continuous family
of original physical points over the initial ray, form a jointly continuous
material strip. All projection, transverse-normal and height bounds hold on
the very same strip, throughout an unbounded interval of radii. -/
theorem every_continuous_original_family_on_a_ray_extends_to_one_controlled_equatorial_material_strip
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε)
    (β:C(unitInterval,E3))(tang:∀t,inner ℝ (β t) m=0)(size:∀t,1/2≤‖β t‖ ∧ ‖β t‖≤2):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ε>0,∃B:ℝ,0<B ∧ ∀b:C(Ici B,s.carrier),
      (∀r:Ici B,fixedNormalProjection m (X (b r))=(r:ℝ) • β 0 ∧ |inner ℝ m (X (b r))|≤(r:ℝ)/2)→
      ∃G:C(unitInterval × Ici B,s.carrier),(∀r,G (0,r)=b r) ∧ ∀t r,
        fixedNormalProjection m (X (G (t,r)))=(r:ℝ) • β t ∧
        |inner ℝ m (X (G (t,r))-X (b r))|≤ε*(r:ℝ) ∧ inner ℝ m (N (G (t,r)))≠0:=by
  intro X ε ep
  let η:=min ε (1/4:ℝ)
  have hp:0<η:=lt_min ep (by norm_num)
  obtain ⟨R,pr,lifts⟩:=every_fixed_projected_equatorial_path_lifts_from_every_material_sheet_with_sublinear_height_error
    s N nc unit orth mu tilt β tang size η hp
  obtain ⟨Q,pq,transv⟩:=distant_comparable_equatorial_cylinders_only_contain_projection_regular_points X N mu tilt
  let B:=max R Q
  have bp:0<B:=pr.trans_le (le_max_left _ _)
  refine ⟨B,bp,?_⟩
  intro b ready
  let U:Set s.carrier:={p|inner ℝ m (N p)≠0}
  let P:=concentrationPlaneProjection mu
  let F:=P ∘ X
  have same(v:E3):P (fixedNormalProjection m v)=P v:=by
    rw [fixedNormalProjection_apply,projectedTangentVelocity,map_sub,map_smul,show P m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero,sub_zero]
  let f:C(unitInterval × Ici B,ℂ):=⟨fun z=>(z.2:ℝ) • P (β z.1), (continuous_subtype_val.comp continuous_snd).smul (P.continuous.comp (β.continuous.comp continuous_fst))⟩
  let C:=fun (r:Ici B)(t:unitInterval)(p:s.carrier)=>fixedNormalProjection m (X p)=(r:ℝ) • β t ∧
    |inner ℝ m (X p-X (b r))|≤ε*(r:ℝ) ∧ inner ℝ m (N p)≠0
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  obtain ⟨op,loc⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s N nc unit orth mu
  have individual(r:Ici B):∃γ:C(unitInterval,s.carrier),γ 0=b r ∧ ∀t,γ t∈U ∧ F (γ t)=f (t,r) ∧ C r t (γ t):=by
    have rr:0<(r:ℝ):=bp.trans_le r.2
    obtain ⟨γ,root,good⟩:=lifts r ((le_max_left R Q).trans r.2) (b r) (ready r).1 (ready r).2
    refine ⟨γ,root,?_⟩
    intro t
    obtain ⟨coord,err⟩:=good t
    have mag:‖fixedNormalProjection m (X (γ t))‖=(r:ℝ)*‖β t‖:=by rw [coord,norm_smul,Real.norm_of_nonneg rr.le]
    have lo:(r:ℝ)/2≤‖fixedNormalProjection m (X (γ t))‖:=by rw [mag];linarith only [mul_le_mul_of_nonneg_left (size t).1 rr.le]
    have hi:‖fixedNormalProjection m (X (γ t))‖≤2*(r:ℝ):=by rw [mag,mul_comm];exact mul_le_mul_of_nonneg_right (size t).2 rr.le
    have hq:|inner ℝ m (X (γ t))|≤(r:ℝ):=by
      rw [inner_sub_right] at err
      have e:=abs_add_le (inner ℝ m (X (γ t))-inner ℝ m (X (b r))) (inner ℝ m (X (b r)))
      rw [sub_add_cancel] at e
      linarith only [e,err,(ready r).2,mul_le_mul_of_nonneg_right (min_le_right ε (1/4:ℝ)) rr.le,rr]
    have tr:=transv r ((le_max_right R Q).trans r.2) _ lo hi hq
    refine ⟨tr,?_,coord,err.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) rr.le),tr⟩
    change P (X (γ t))=(r:ℝ) • P (β t)
    rw [←same (X (γ t)),coord,map_smul]
  obtain ⟨G,root,good⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family F op loc f b b.continuous C individual
  exact ⟨G,root,fun t r=>(good t r).2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_continuous_original_family_on_a_ray_extends_to_one_controlled_equatorial_material_strip
