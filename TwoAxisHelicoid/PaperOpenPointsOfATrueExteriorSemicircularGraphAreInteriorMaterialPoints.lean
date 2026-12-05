import TwoAxisHelicoid.PaperGenuineSemicircularMaterialSectionsHaveOpenInteriorAtEveryInteriorPolarParameter
import TwoAxisHelicoid.PaperEveryIsometricComplexProjectionIsLocallyInjectiveOnTheTransverseOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace unitInterval
/-- Away from its three actual parameter edges the genuine exterior
semicircular sheet contains a full open neighborhood in the surface. -/
theorem a_true_transverse_semicircular_graph_contains_a_material_neighborhood_at_every_interior_parameter
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(piso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    {B:ℝ}(bp:0<B)(G:C(unitInterval×Ici B,s.carrier)):
    let X:=coordinateToEuclidean ∘ s.position
    (∀t:unitInterval,∀r:Ici B,P (X (G (t,r)))=(r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I) ∧
      inner ℝ m (N (G (t,r)))≠0)→
    ∀t:unitInterval,0<(t:ℝ)→(t:ℝ)<1→∀r:Ici B,B<(r:ℝ)→G (t,r)∈interior (range G):=by
  intro X data
  let clip:=projIcc (0:ℝ) 1 zero_le_one
  let radius:=fun r:ℝ=>(⟨max B r,le_max_left B r⟩:Ici B)
  let g:=fun z:ℝ×ℝ=>G (clip z.2,radius z.1)
  have cr:Continuous radius:=(continuous_const.max continuous_id).subtype_mk _
  have cg:Continuous g:=G.continuous.comp ((continuous_projIcc.comp continuous_snd).prodMk (cr.comp continuous_fst))
  have ident(r t:ℝ)(hr:B≤r)(ht:t∈Icc 0 1):g (r,t)=G (⟨t,ht⟩,⟨r,hr⟩):=by
    dsimp only [g,clip,radius]
    rw [projIcc_of_mem zero_le_one ht]
    congr 2
    exact Subtype.ext (max_eq_right hr)
  have cX:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have pr(r:ℝ)(hr:B≤r)(t:ℝ)(ht:t∈Icc 0 1):P (X (g (r,t)))=(r:ℂ)*Complex.exp (((Real.pi*t:ℝ):ℂ)*Complex.I):=by
    rw [ident r t hr ht]
    exact (data ⟨t,ht⟩ ⟨r,hr⟩).1
  have loc(r:ℝ)(hr:B≤r)(t:ℝ)(ht:t∈Icc 0 1):∃U∈𝓝 (g (r,t)),InjOn (P ∘ X) U:=by
    rw [ident r t hr ht]
    exact isometric_complex_horizontal_coordinates_separate_original_points_near_each_transverse_point s N nc unit orth mu P piso _ (data _ _).2
  have inside:=a_genuine_semicircular_material_section_contains_a_neighborhood_of_each_interior_point (P ∘ X) (P.continuous.comp cX) g cg bp pr loc
  intro t tp toR r rb
  have incl:G (t,r)∈interior (g '' (Icc B ((r:ℝ)+1) ×ˢ Icc 0 1)):=by
    have a:=inside ((r:ℝ)+1) r ⟨rb,by linarith⟩ t ⟨tp,toR⟩
    rw [ident r t r.2 t.2] at a
    exact a
  apply interior_mono _ incl
  rintro _ ⟨z,_,rfl⟩
  exact ⟨(clip z.2,radius z.1),rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_transverse_semicircular_graph_contains_a_material_neighborhood_at_every_interior_parameter
