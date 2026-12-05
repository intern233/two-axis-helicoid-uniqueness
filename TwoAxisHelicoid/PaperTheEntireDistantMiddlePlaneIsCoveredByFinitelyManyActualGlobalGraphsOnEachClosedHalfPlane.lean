import TwoAxisHelicoid.PaperAllOriginalMiddlePlanePointsAreExhaustedByFinitelyManyGlobalMaterialGraphsBetweenTheWalls
import TwoAxisHelicoid.PaperTheTwoGenuineExteriorHalfPlaneWallsTrapTheEntireMiddleHorizontalPlaneOfTheOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- On the whole closed exterior half-plane (including both straight
boundary rays) finitely many continuous original material graphs exhaust
the middle-plane points. The same graphs followed by the actual axial
half turn give the complete reflected half-plane with the same finite
number of sections. -/
theorem the_entire_true_middle_plane_is_exhausted_on_both_closed_exterior_half_planes_by_finitely_many_global_material_graphs
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let Q:=fun p=>fixedNormalProjection m (X p)
    let H:=fun p=>inner ℝ m (X p)
    ∃(u:E3)(P:E3→L[ℝ]ℂ)(β:C(unitInterval,E3))(f:s.carrier≃ₜs.carrier),
      ((m=e1 ∧ u=e3) ∨ (m=e3 ∧ u=e1)) ∧ (∀r:ℝ,r • u∈s.image) ∧
      (∀v,‖fixedNormalProjection m v‖=‖P v‖) ∧ (∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧
      β 0=u ∧ β 1= -u ∧ (∀t,‖β t‖=1 ∧ inner ℝ m (β t)=0 ∧ P (β t)=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)) ∧
      (∀p,Q (f p)= -Q p ∧ H (f p)=H p) ∧ ∃B:ℝ,0<B ∧ ∀r:ℝ,r≥B→
        ∃(n:ℕ)(G:Fin n→C(unitInterval×Ici r,s.carrier)),
        (∀i t ρ,Q (G i (t,ρ))=(ρ:ℝ) • β t ∧ |H (G i (t,ρ))|≤(ρ:ℝ)/2 ∧ inner ℝ m (N (G i (t,ρ)))≠0) ∧
        ∀t:unitInterval,∀ρ:Ici r,∀p,H p=0→
          (Q p=(ρ:ℝ) • β t→∃!i,G i (t,ρ)=p) ∧ (Q p= -(ρ:ℝ) • β t→∃!i,f (G i (t,ρ))=p):=by
  intro X Q H
  obtain ⟨u,P,β,f,_,tag,ul,iso,ker,b0,b1,geom,ff,_,L,lp,walls⟩:=all_sufficiently_large_true_exterior_half_planes_have_positive_and_negative_material_walls_over_the_same_projection s N nc unit orth horizontal vertical axis mu tilt
  obtain ⟨D,_,base⟩:=all_points_enclosed_by_two_far_genuine_walls_are_exhausted_by_finitely_many_global_material_sections s N nc unit orth axis mu tilt
  obtain ⟨T,_,tr⟩:=distant_comparable_equatorial_cylinders_only_contain_projection_regular_points X N mu tilt
  let B:=max (max L D) T
  have lB:L≤B:=(le_max_left _ _).trans (le_max_left _ _)
  have dB:D≤B:=(le_max_right _ _).trans (le_max_left _ _)
  have tB:T≤B:=le_max_right _ _
  refine ⟨u,P,β,f,tag,ul,iso,ker,b0,b1,geom,ff,B,lp.trans_le lB,?_⟩
  intro r rb
  obtain ⟨pos,neg,wall⟩:=walls r (lB.trans rb)
  let E:=unitInterval×Ici r
  let _:ContractibleSpace unitInterval:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,(0:unitInterval).2⟩
  let _:ContractibleSpace (Ici r):=(convex_Ici r).contractibleSpace ⟨r,le_refl r⟩
  let _:LocallyPathConnectedSpace unitInterval:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let _:LocallyPathConnectedSpace (Ici r):=(convex_Ici r).locallyPathConnectedSpace
  let b:C(E,E3):=⟨fun w=>(w.2:ℝ) • β w.1,(continuous_subtype_val.comp continuous_snd).smul (β.continuous.comp continuous_fst)⟩
  let o:E:=(0,⟨r,le_refl r⟩)
  have cH:Continuous H:=(innerSL ℝ m).continuous.comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  let lo:C(E,ℝ):=⟨H ∘ neg,cH.comp neg.continuous⟩
  let hi:C(E,ℝ):=⟨H ∘ pos,cH.comp pos.continuous⟩
  have rp(w:E):0<(w.2:ℝ):=lp.trans_le ((lB.trans rb).trans w.2.2)
  have bn(w:E):‖b w‖=(w.2:ℝ):=by change ‖(w.2:ℝ) • β w.1‖=_;rw [norm_smul,(geom _).1,mul_one,Real.norm_eq_abs,abs_of_pos (rp w)]
  have left(w:E):Q (neg w)=b w ∧ H (neg w)<0 ∧ |H (neg w)|≤(w.2:ℝ)/2:=⟨(wall w.1 w.2).2.1,(wall w.1 w.2).2.2.2.1,(wall w.1 w.2).2.2.2.2.2.1⟩
  have right(w:E):Q (pos w)=b w ∧ 0<H (pos w) ∧ |H (pos w)|≤(w.2:ℝ)/2:=⟨(wall w.1 w.2).1,(wall w.1 w.2).2.2.1,(wall w.1 w.2).2.2.2.2.1⟩
  have resol(p):X p=Q p+H p • m:=by
    change X p=fixedNormalProjection m (X p)+inner ℝ m (X p) • m
    rw [fixedNormalProjection_apply,projectedTangentVelocity,real_inner_comm m (X p)]
    abel
  obtain ⟨n,G,sheets,all⟩:=base o b lo hi (fun w=>⟨by change inner ℝ m ((w.2:ℝ) • β w.1)=0;rw [real_inner_smul_right,(geom _).2.1,mul_zero],by rw [bn];exact (dB.trans rb).trans w.2.2⟩)
    (fun w=>⟨(left w).2.1.trans (right w).2.1,by rw [bn];exact (left w).2.2.trans (half_le_self (rp w).le),by rw [bn];exact (right w).2.2.trans (half_le_self (rp w).le)⟩)
    (fun w=>⟨⟨neg w,(resol _).trans (by rw [(left w).1];rfl)⟩,⟨pos w,(resol _).trans (by rw [(right w).1];rfl)⟩⟩)
  refine ⟨n,G,?_,?_⟩
  · intro i t ρ
    let w:E:=(t,ρ)
    obtain ⟨proj,between⟩:=sheets i w
    change Q (G i w)=b w at proj
    have bound:|H (G i w)|≤(ρ:ℝ)/2:=abs_le.mpr ⟨(abs_le.mp (left w).2.2).1.trans between.1,between.2.trans (abs_le.mp (right w).2.2).2⟩
    have normQ:‖Q (G i w)‖=(ρ:ℝ):=proj ▸ bn w
    have reg:=tr (ρ:ℝ) ((tB.trans rb).trans ρ.2) (G i w)
      (by change (ρ:ℝ)/2≤‖Q (G i w)‖;rw [normQ];exact half_le_self (rp w).le)
      (by change ‖Q (G i w)‖≤2*(ρ:ℝ);rw [normQ];linarith only [rp w])
      (by change |H (G i w)|≤_;exact bound.trans (half_le_self (rp w).le))
    exact ⟨proj,bound,reg⟩
  · intro t ρ p hp
    let w:E:=(t,ρ)
    have incl(q:s.carrier)(zero:H q=0)(qp:Q q=b w):∃!i,G i w=q:=all w q qp ⟨(left w).2.1.le.trans_eq zero.symm,zero.trans_le (right w).2.1.le⟩
    constructor
    · exact incl p hp
    · intro qp
      let q:=f.symm p
      have fq:f q=p:=f.apply_symm_apply _
      have z:H q=0:=((ff q).2).symm.trans ((congrArg H fq).trans hp)
      have qv:Q q=b w:=by
        have e:Q p= -Q q:=fq ▸ (ff q).1
        rw [qp,neg_smul,neg_inj] at e
        exact e.symm
      obtain ⟨i,gi,unique⟩:=incl q z qv
      exact ⟨i,(congrArg f gi).trans fq,fun j hj=>unique j (f.injective (hj.trans fq.symm))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_true_middle_plane_is_exhausted_on_both_closed_exterior_half_planes_by_finitely_many_global_material_graphs

