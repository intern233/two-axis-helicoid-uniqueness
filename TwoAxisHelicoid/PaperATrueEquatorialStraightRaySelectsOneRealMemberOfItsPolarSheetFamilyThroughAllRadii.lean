import TwoAxisHelicoid.PaperLargeComparableEquatorialCylindersContainOnlyTransversePointsOfTheMaterialProjection
import TwoAxisHelicoid.PaperOneRegularPhysicalLiftForcesUniquenessOnTheEntireConnectedParameterSet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A family of continuous material lifts of a distant equatorial
straight ray contains the whole true ray in a single sheet as soon as
it covers the marked axis point at its initial radius. -/
theorem a_distant_true_transverse_straight_ray_selects_one_single_material_sheet_along_its_entire_length
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀p,‖N p‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    let Q:=fun p=>fixedNormalProjection m (X p)
    (∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,R≤‖X p‖→κ≤‖‖X p‖⁻¹ • X p-inner ℝ (‖X p‖⁻¹ • X p) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε)→
    ∃R:ℝ,0<R ∧ ∀(B:ℝ),R≤B→∀u:E3,‖u‖=1→inner ℝ m u=0→(∀t:ℝ,t • u∈s.image)→
    ∀{ι:Type*}(g:ι→C(Ici B,s.carrier)),(∀i r,Q (g i r)=(r:ℝ) • u)→
    (∀p:s.carrier,X p=B • u→∃i,g i ⟨B,show B≤B from le_rfl⟩=p)→∃i,∀r:Ici B,X (g i r)=(r:ℝ) • u:=by
  intro X Q tilt
  obtain ⟨R,rp,trans⟩:=distant_comparable_equatorial_cylinders_only_contain_projection_regular_points X N mu tilt
  refine ⟨R,rp,?_⟩
  intro B big u un perp line ι g projection initial
  choose p loc using line
  have xp(t:ℝ):X (p t)=t • u:=loc t
  have emb:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  have cp:Continuous p:=emb.continuous_iff.mpr (by change Continuous (fun t:ℝ=>X (p t));simp only [xp];fun_prop)
  let b:C(Ici B,s.carrier):=⟨fun r=>p r,cp.comp continuous_subtype_val⟩
  have xb(r:Ici B):X (b r)=(r:ℝ) • u:=xp r
  have qb(r:Ici B):Q (b r)=(r:ℝ) • u:=by
    change fixedNormalProjection m (X (b r))=_
    rw [xb,map_smul,fixedNormalProjection_apply,projectedTangentVelocity,show inner ℝ u m=0 by rw [real_inner_comm];exact perp,zero_smul,sub_zero]
  have regular(r:Ici B):inner ℝ m (N (b r))≠0:=by
    have hi:R≤(r:ℝ):=big.trans r.property
    have pr:0<(r:ℝ):=rp.trans_le hi
    have len:‖Q (b r)‖=(r:ℝ):=by rw [qb,norm_smul,Real.norm_eq_abs,abs_of_pos pr,un,mul_one]
    apply trans _ hi (b r)
    · change _≤‖Q (b r)‖;rw [len];linarith
    · change ‖Q (b r)‖≤_;rw [len];linarith
    · rw [xb,real_inner_smul_right,perp,mul_zero,abs_zero];exact pr.le
  obtain ⟨i,start⟩:=initial (p B) (xp B)
  let _:PreconnectedSpace (Ici B):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have eq:=a_transverse_material_lift_of_the_physical_projection_is_unique s N nc unit orth mu b (g i) regular
    (fun r=>(qb r).trans (projection i r).symm) (⟨B,show B≤B from le_rfl⟩:Ici B) start.symm
  exact ⟨i,fun r=>(congrArg X (eq r)).symm.trans (xb r)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_distant_true_transverse_straight_ray_selects_one_single_material_sheet_along_its_entire_length
