import TwoAxisHelicoid.PaperEveryLeafInABoundedParallelSlabOfAnArbitraryBlowdownHasAUniformExteriorProjectionSectionAtEachDistantPoint
import TwoAxisHelicoid.PaperAUniformTimeSubdivisionGluesLocalHeightControlledLiftsForArbitraryIndexedPhysicalPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval

/-- Every continuous exterior projected path beginning on a bounded-height leaf
has an actual continuous spatial lift through its chosen initial point,
staying in the same leaf for the full duration of the path. -/
theorem the_entire_exterior_of_a_bounded_height_leaf_of_an_arbitrary_original_blowdown_has_continuous_path_lifting_from_every_material_seed
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃(n:E3)(P:E3→L[ℝ]ℂ),IsFlatBlowdownPlane A n 0 ∧ (∀u,‖P u‖≤‖u‖) ∧
      (∀u,‖u‖≤‖P u‖+|inner ℝ u n|) ∧ ∀H>0,∃R>0,∀y∈L \ S,
        (∀z∈A.leaf y,|inner ℝ z n|≤H) → ∀β:C(unitInterval,ℂ),β 0=P y →
        (∀t,R<‖β t‖) → ∃γ:C(unitInterval,E3),γ 0=y ∧ ∀t,γ t∈A.leaf y ∧ P (γ t)=β t := by
  classical
  obtain ⟨n,P,ρ,flat,drop,split,rp,charts⟩:=every_bounded_height_leaf_of_an_arbitrary_original_blowdown_has_large_centered_horizontal_projection_sections_at_all_of_its_exterior_points
    s finer sh A blow regular hits outside
  refine ⟨n,P,flat,drop,split,?_⟩
  intro H hp
  obtain ⟨R,Rp,sections⟩:=charts H hp
  refine ⟨R,Rp,?_⟩
  intro y yr band β start away
  let rel:=fun (t:unitInterval)(q:E3)=>q∈A.leaf y ∧ P q=β t
  obtain ⟨N,_,chain⟩:=a_fixed_subdivision_of_time_glues_controlled_local_lifts_of_any_continuous_family_of_paths β (mul_pos rp Rp)
  have initial:rel 0 y:=⟨A.mem_leaf_self _,start.symm⟩
  obtain ⟨γ,base,good⟩:=chain rel (fun _=>0) y (δ:=0) le_rfl initial (by
    intro t q hq _
    have qleaf:q∈A.leaf y:=hq.1
    have qr:=A.leaf_subset_regular yr qleaf
    have peq:P q=β t:=hq.2
    have far:R<‖P q‖:=peq ▸ away t
    have eq:A.leaf q=A.leaf y:=(A.leaf_eq_or_disjoint q y).resolve_right
      (Set.not_disjoint_iff.mpr ⟨q,A.mem_leaf_self _,qleaf⟩)
    obtain ⟨F,fc,center,proj⟩:=sections q qr far (eq ▸ band)
    let U:=β ⁻¹' ball (β t) (ρ*R)
    have into(j:unitInterval)(hj:j∈U):β j∈ball (P q) (ρ*‖q‖):=by
      apply mem_ball.mpr
      rw [peq]
      exact (mem_ball.mp hj).trans_le (mul_le_mul_of_nonneg_left (far.le.trans (drop _)) rp.le)
    let sub:U→ball (P q) (ρ*‖q‖):=fun j=>⟨β j,into j j.2⟩
    let f(j:unitInterval):E3:=if hj:j∈U then F (sub ⟨j,hj⟩) else q
    have cs:Continuous sub:=Continuous.subtype_mk (β.continuous.comp continuous_subtype_val) _
    have cfun:ContinuousOn f U:=by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (fc.comp cs).congr (fun j=>by change F (sub j)=f j;simp only [f,j.2,dite_eq_left])
    have tin:t∈U:=mem_ball_self (mul_pos rp Rp)
    refine ⟨f,cfun,?_,?_⟩
    · rw [show f t=F (sub ⟨t,tin⟩) by simp only [f,tin,dite_eq_left]]
      exact center _ peq.symm
    · intro j close
      have uj:j∈U:=mem_ball.mpr close
      rw [show f j=F (sub ⟨j,uj⟩) by simp only [f,uj,dite_eq_left]]
      have go:=proj (sub ⟨j,uj⟩)
      exact ⟨⟨eq ▸ go.1,go.2⟩,by simp⟩)
  exact ⟨γ,base,fun t=>(good t).1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_exterior_of_a_bounded_height_leaf_of_an_arbitrary_original_blowdown_has_continuous_path_lifting_from_every_material_seed
