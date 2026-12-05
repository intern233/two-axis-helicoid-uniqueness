import TwoAxisHelicoid.PaperAllEquatorialMaterialPointsCanBeContinuedArbitrarilyFarOutTheSameRadialRay
import TwoAxisHelicoid.PaperArbitraryPointwiseChosenControlledLiftsGlueIntoOneOriginalMaterialFamily
import TwoAxisHelicoid.PaperTheActualHorizontalProjectionIsALocalChartOnEveryTransverseMaterialSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
/-- Continue an arbitrary continuous material family on a single large circle
outward over all radii. The same family is jointly continuous including its
initial circle, projects exactly to the given rays, and stays in the low cone. -/
theorem every_low_material_family_on_a_large_circle_extends_to_one_jointly_continuous_outward_sheet
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃A>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      A≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ε>0,∃B:ℝ,0<B ∧ ∀r≥B,∀(T:Type)[TopologicalSpace T](u:C(T,E3))(b:C(T,s.carrier)),
      (∀v:T,‖u v‖=1 ∧ inner ℝ (u v) m=0 ∧ fixedNormalProjection m (X (b v))=r • u v ∧ |inner ℝ m (X (b v))|≤r/2)→
      ∃G:C(T×Ici r,s.carrier),(∀v,G (v,⟨r,show r≤r from le_rfl⟩)=b v) ∧
        ∀v:T,∀R:Ici r,fixedNormalProjection m (X (G (v,R)))=(R:ℝ) • u v ∧
          |inner ℝ m (X (G (v,R))-X (b v))|≤ε*((R:ℝ)-r) ∧
          |inner ℝ m (X (G (v,R)))|≤(R:ℝ)/2 ∧ inner ℝ m (N (G (v,R)))≠0:=by
  intro X ε ep
  obtain ⟨B,bp,travel⟩:=every_low_equatorial_material_point_lifts_every_outward_radius_with_linear_increment_bound s N nc unit orth mu tilt ε ep
  refine ⟨B,bp,?_⟩
  intro r big T inst u b init
  let Z:=T×Ici r
  let Q:=concentrationPlaneProjection mu
  let U:Set s.carrier:={q|inner ℝ m (N q)≠0}
  let F:=Q ∘ X
  let a:=fun (t:unitInterval)(z:Z)=>r+(t:ℝ)*((z.2:ℝ)-r)
  let β:C(unitInterval×Z,ℂ):=⟨fun v=>a v.1 v.2 • Q (u v.2.1),by
    dsimp only [a];exact (continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).sub continuous_const))).smul
      (Q.continuous.comp (u.continuous.comp (continuous_fst.comp continuous_snd)))⟩
  let C:=fun (z:Z)(t:unitInterval)(q:s.carrier)=>fixedNormalProjection m (X q)=a t z • u z.1 ∧
     |inner ℝ m (X q-X (b z.1))|≤ε*(a t z-r) ∧ |inner ℝ m (X q)|≤a t z/2 ∧ inner ℝ m (N q)≠0
  have collapse(v:E3):Q (fixedNormalProjection m v)=Q v:=by
    rw [fixedNormalProjection_apply,projectedTangentVelocity,map_sub,map_smul,show Q m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero,sub_zero]
  have individual(z:Z):∃g:C(unitInterval,s.carrier),g 0=b z.1 ∧ ∀t:unitInterval,g t∈U ∧ F (g t)=β (t,z) ∧ C z t (g t):=by
    obtain ⟨un,perp,initial,height⟩:=init z.1
    obtain ⟨g,zero,good⟩:=travel r big z.2 z.2.2 (u z.1) un perp (b z.1) initial height
    refine ⟨g,zero,?_⟩
    intro t
    have data:C z t (g t):=good t
    refine ⟨data.2.2.2,?_,data⟩
    change Q (X (g t))=a t z • Q (u z.1)
    rw [←collapse (X (g t)),data.1,map_smul]
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  obtain ⟨op,loc⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s N nc unit orth mu
  obtain ⟨g,_,good⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family F op loc β (fun z:Z=>b z.1)
    (b.continuous.comp continuous_fst) C individual
  let G:C(Z,s.carrier):=⟨fun z=>g (1,z),g.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have data(v:T)(R:Ici r):fixedNormalProjection m (X (G (v,R)))=(R:ℝ) • u v ∧
      |inner ℝ m (X (G (v,R))-X (b v))|≤ε*((R:ℝ)-r) ∧ |inner ℝ m (X (G (v,R)))|≤(R:ℝ)/2 ∧ inner ℝ m (N (G (v,R)))≠0:=by
    have endData:= (good (1:unitInterval) ((v,R):Z)).2.2
    have one:a 1 ((v,R):Z)=(R:ℝ):=by dsimp [a];ring
    simpa only [C,one,G,ContinuousMap.coe_mk] using endData
  refine ⟨G,?_,data⟩
  intro v
  let j:Ici r:=⟨r,show r≤r from le_rfl⟩
  have dir:=data v j
  have normH:inner ℝ m (X (G (v,j))-X (b v))=0:=by
    have small:=dir.2.1
    change |inner ℝ m (X (G (v,j))-X (b v))|≤ε*(r-r) at small
    rw [sub_self,mul_zero] at small
    exact abs_nonpos_iff.mp small
  have proj:fixedNormalProjection m (X (G (v,j))-X (b v))=0:=by rw [map_sub,dir.1,(init v).2.2.1];exact sub_self _
  have cross:inner ℝ (X (G (v,j))-X (b v)) m=0:=by rw [real_inner_comm];exact normH
  rw [fixedNormalProjection_apply,projectedTangentVelocity,cross,zero_smul,sub_zero] at proj
  apply s.closedEmbedding.injective
  exact surfaceCartesianEquiv.symm.injective (sub_eq_zero.mp proj)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_low_material_family_on_a_large_circle_extends_to_one_jointly_continuous_outward_sheet
