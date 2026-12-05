import TwoAxisHelicoid.PaperNoClosedOriginalEndLiftCanMakeANonzeroTurnAroundItsPhysicalStraightAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Complex
open scoped Topology
/-- Two actual end paths with a common start and a common endpoint have
identical transverse logarithmic increments. This applies in particular
to a path and its reflection in a second physical axis. -/
theorem two_original_material_paths_with_the_same_endpoints_have_the_same_logarithmic_increment_at_large_radius
    (s:PaperSurface)(m:E3)(mn:m≠0)(line:∀t:ℝ,t • m∈s.image)
    (P:E3→ℂ)(cp:Continuous P)(ker:∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)):
    let X:=coordinateToEuclidean ∘ s.position
    ∃D:ℝ,0<D ∧ ∀(γ δ:C(unitInterval,s.carrier))(w v:C(unitInterval,ℂ)),
      (∀t,D≤‖P (X (γ t))‖ ∧ D≤‖P (X (δ t))‖)→
      (∀t,Complex.exp (w t)=P (X (γ t)) ∧ Complex.exp (v t)=P (X (δ t)))→
      γ 0=δ 0→γ 1=δ 1→w 1-w 0=v 1-v 0:=by
  intro X
  obtain ⟨K,ck,logs,_⟩:=every_original_end_loop_outside_one_genuine_axis_has_zero_transverse_logarithmic_increment s m mn line P cp ker
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  obtain ⟨b,bd⟩:=(ck.image (cp.comp cx)).isBounded.subset_closedBall (0:ℂ)
  let D:=max 0 b+1
  have db:b<D:=by dsimp [D];linarith only [le_max_right (0:ℝ) b]
  have dp:0<D:=by dsimp [D];linarith only [le_max_left (0:ℝ) b]
  let U:=Kᶜ∩{p:s.carrier|P (X p)≠0}
  have inU(p:s.carrier)(h:D≤‖P (X p)‖):p∈U:=⟨fun hk=>(db.trans_le h).not_ge (mem_closedBall_zero_iff.mp (bd (mem_image_of_mem (P ∘ X) hk))),norm_pos_iff.mp (dp.trans_le h)⟩
  refine ⟨D,dp,?_⟩
  intro γ δ w v far eq start finish
  let T:=connectedComponentIn U (γ 0)
  obtain ⟨L,fact⟩:=logs (γ 0) (inU _ (far 0).1)
  have formula(η:C(unitInterval,s.carrier))(f:C(unitInterval,ℂ))(h0:η 0=γ 0)(large:∀t,D≤‖P (X (η t))‖)
      (pr:∀t,Complex.exp (f t)=P (X (η t))):∃a b:T,a.1=η 0 ∧ b.1=η 1 ∧ L b-L a=f 1-f 0:=by
    have within:range η⊆T:=(isPreconnected_range η.continuous).subset_connectedComponentIn
      ⟨0,h0⟩ (by rintro _ ⟨t,rfl⟩;exact inU _ (large t))
    let g:unitInterval→T:=fun t=>⟨η t,within (mem_range_self t)⟩
    let E:Type:={z:ℂ//z≠0}
    let π:ℂ→E:=fun z=>⟨Complex.exp z,Complex.exp_ne_zero z⟩
    have cov:IsCoveringMap π:=Complex.isCoveringMap_exp
    let h:=fun t:unitInterval=>f t+(L (g 0)-f 0)
    have ofst:(fun t=>L (g t))=h:=(T2Space.isSeparatedMap π).eq_of_comp_eq cov.isLocalHomeomorph.isLocallyInjective
      (L.continuous.comp (η.continuous.subtype_mk _)) (f.continuous.add continuous_const) (by
        funext t;apply Subtype.ext
        change Complex.exp (L (g t))=Complex.exp (f t+(L (g 0)-f 0))
        rw [Complex.exp_add,Complex.exp_sub,fact,fact,←pr 0,div_self (Complex.exp_ne_zero _),mul_one,pr t]) 0 (by dsimp [h];ring)
    refine ⟨g 0,g 1,rfl,rfl,?_⟩
    have e:=congrFun ofst 1
    change L (g 1)=f 1+(L (g 0)-f 0) at e
    linear_combination e
  obtain ⟨ag,bg,ag0,bg1,one⟩:=formula γ w rfl (fun t=>(far t).1) (fun t=>(eq t).1)
  obtain ⟨ad,bd,ad0,bd1,two⟩:=formula δ v start.symm (fun t=>(far t).2) (fun t=>(eq t).2)
  have a:ag=ad:=Subtype.ext (ag0.trans (start.trans ad0.symm))
  have b:bg=bd:=Subtype.ext (bg1.trans (finish.trans bd1.symm))
  rwa [←one,a,b]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_original_material_paths_with_the_same_endpoints_have_the_same_logarithmic_increment_at_large_radius
