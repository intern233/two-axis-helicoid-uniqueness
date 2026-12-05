import TwoAxisHelicoid.PaperDistantPhysicalSemicircleSheetsHaveArbitrarilySmallNegativeAffineHeightError
import TwoAxisHelicoid.PaperGenuineSemicircularMaterialSectionsHaveOpenInteriorAtEveryInteriorPolarParameter
import TwoAxisHelicoid.PaperEveryIsometricComplexProjectionIsLocallyInjectiveOnTheTransverseOriginalSurface
import TwoAxisHelicoid.PaperActualPhysicalHalfPlaneSheetsObeyAnAffineHeightBarrierAtInfinity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace unitInterval
/-- A true transverse, semicircular graph with nonnegative edge heights
has a uniform lower bound on its signed harmonic height on the entire sheet,
including every large radius. No rate of decay of the original normal tilt
or growth bound on the polar derivatives of the parametrization is required. -/
theorem the_signed_height_of_a_true_semicircular_material_sheet_is_bounded_below_on_the_whole_half_plane
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε)
    (P:E3→L[ℝ]ℂ)(piso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (h:E3→L[ℝ]ℝ)(habs:∀v,|h v|=|inner ℝ m v|){B:ℝ}(bp:0<B)(G:C(unitInterval×Ici B,s.carrier)):
    let X:=coordinateToEuclidean ∘ s.position
    (∀t:unitInterval,∀r:Ici B,P (X (G (t,r)))=(r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I) ∧
      |inner ℝ m (X (G (t,r)))|≤(r:ℝ) ∧ inner ℝ m (N (G (t,r)))≠0)→
    (∀r:Ici B,0≤h (X (G (0,r))) ∧ 0≤h (X (G (1,r))))→
    ∃b:ℝ,∀t:unitInterval,∀r:Ici B,b≤h (X (G (t,r))):=by
  intro X data boundary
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
  let y:=Complex.imCLM.comp P
  have cX:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have pr(r:ℝ)(hr:B≤r)(t:ℝ)(ht:t∈Icc 0 1):P (X (g (r,t)))=(r:ℂ)*Complex.exp (((Real.pi*t:ℝ):ℂ)*Complex.I):=by
    rw [ident r t hr ht]
    exact (data ⟨t,ht⟩ ⟨r,hr⟩).1
  have loc(r:ℝ)(hr:B≤r)(t:ℝ)(ht:t∈Icc 0 1):∃U∈𝓝 (g (r,t)),InjOn (P ∘ X) U:=by
    rw [ident r t hr ht]
    exact isometric_complex_horizontal_coordinates_separate_original_points_near_each_transverse_point s N nc unit orth mu P piso _ (data _ _).2.2
  have inside:=a_genuine_semicircular_material_section_contains_a_neighborhood_of_each_interior_point (P ∘ X) (P.continuous.comp cX) g cg bp pr loc
  have yup(r:ℝ)(hr:B≤r)(t:ℝ)(ht:t∈Icc 0 1):0≤y (X (g (r,t))):=by
    change 0≤(P (X (g (r,t)))).im
    rw [pr r hr t ht]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg (bp.le.trans hr) (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le))
  let v:=fun t:ℝ=>h (X (g (B,t)))
  have cv:Continuous v:=h.continuous.comp (cX.comp (cg.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨w,_,small⟩:=isCompact_Icc.exists_isMinOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) cv.continuousOn
  let b:= min 0 (v w)
  have bz:b≤0:=min_le_left _ _
  have edge(r:ℝ)(hr:B≤r):b≤h (X (g (r,0))) ∧ b≤h (X (g (r,1))):=by
    rw [ident r 0 hr (by norm_num),ident r 1 hr (by norm_num)]
    exact ⟨bz.trans (boundary ⟨r,hr⟩).1,bz.trans (boundary ⟨r,hr⟩).2⟩
  have outer(δ:ℝ)(dp:0<δ):∃Q:ℝ,∀T≥Q,∀t∈Icc (0:ℝ) 1,b≤h (X (g (T,t)))+δ*y (X (g (T,t))):=by
    obtain ⟨D,_,atD⟩:=genuine_semicircular_sheets_with_nonnegative_edges_have_arbitrarily_sharp_outer_affine_barriers s N nc unit orth mu tilt P piso h habs δ dp
    refine ⟨max B D,?_⟩
    intro T hT t ht
    let R:Ici B:=⟨T,(le_max_left _ _).trans hT⟩
    let arc:C(unitInterval,s.carrier):=⟨fun u=>G (u,R),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have actual:=atD T ((le_max_right _ _).trans hT) arc (fun u=>⟨(data u R).1,(data u R).2.1⟩) (boundary R).1 (boundary R).2 ⟨t,ht⟩
    rw [ident T t R.2 ht]
    exact bz.trans actual
  have all:=a_material_half_plane_sheet_with_vanishing_negative_outer_slope_has_bounded_height s h y g B b cg.continuousOn inside yup
    (fun t ht=>(min_le_right 0 (v w)).trans (small ht)) edge outer
  refine ⟨b,?_⟩
  intro t r
  have result:=all r r.2 t t.2
  change b≤h (X (g ((r:ℝ),(t:ℝ)))) at result
  rw [ident r t r.2 t.2] at result
  exact result
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_signed_height_of_a_true_semicircular_material_sheet_is_bounded_below_on_the_whole_half_plane
