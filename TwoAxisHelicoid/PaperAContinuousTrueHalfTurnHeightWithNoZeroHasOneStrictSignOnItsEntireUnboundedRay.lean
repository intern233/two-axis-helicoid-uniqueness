import TwoAxisHelicoid.PaperIntegerSheetShiftsOnAnEmbeddedOriginalAngularStripHaveOneStrictOrderAtEveryRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology InnerProductSpace

/-- A single physical half-turn whose height cannot vanish at any outer
radius has one strict sign on that whole unbounded material boundary
ray. -/
theorem a_nonzero_true_material_half_turn_height_has_one_strict_sign_on_the_entire_ray
    (s:PaperSurface)(m:E3){B:ℝ}(G:C(unitInterval×Ici B,s.carrier))(t:unitInterval)
    (nonzero:∀r:Ici B,inner ℝ m (coordinateToEuclidean (s.position (G (t,r))))≠0):
    (∀r:Ici B,0 < inner ℝ m (coordinateToEuclidean (s.position (G (t,r))))) ∨
    (∀r:Ici B,inner ℝ m (coordinateToEuclidean (s.position (G (t,r))))<0):=by
  let H:=fun r:Ici B=>inner ℝ m (coordinateToEuclidean (s.position (G (t,r))))
  have c:Continuous H:=(innerSL ℝ m).continuous.comp (coordinateToEuclidean.continuous.comp
    (s.closedEmbedding.continuous.comp (G.continuous.comp (continuous_const.prodMk continuous_id))))
  let _:PreconnectedSpace (Ici B):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have cov:range H⊆Iio 0∪Ioi 0:=by rintro _ ⟨r,rfl⟩;exact lt_or_gt_of_ne (nonzero r)
  rcases (isPreconnected_range c).subset_or_subset isOpen_Iio isOpen_Ioi
    (disjoint_left.mpr (fun x (a:x<0) (b:0<x)=>a.not_ge b.le)) cov with lo|hi
  · exact Or.inr (fun r=>lo (mem_range_self r))
  · exact Or.inl (fun r=>hi (mem_range_self r))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonzero_true_material_half_turn_height_has_one_strict_sign_on_the_entire_ray
