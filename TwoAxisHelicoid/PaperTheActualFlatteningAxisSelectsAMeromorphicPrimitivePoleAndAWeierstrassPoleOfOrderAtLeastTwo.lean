import TwoAxisHelicoid.PaperTrueOffConeFlatteningForcesTheGenuineAxialHeightDifferentialToBeMeromorphicAtTheActualPuncture
import TwoAxisHelicoid.PaperARealPhysicalHeightUnboundedOnItsTrueAxisIsFrequentlyUnboundedInTheActualPuncture
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric InnerProductSpace Complex Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff unitInterval

/-- The flattening axis selects an actual Cartesian pole direction without
a coordinate-identification hypothesis. Its physical height primitive has
a strict pole and the real Weierstrass height form has order at most -2
in each prescribed puncture chart. -/
theorem the_flattening_true_axis_has_a_genuine_primitive_pole_and_a_height_form_pole_of_order_at_least_two
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N y-m‖<ε ∨ ‖N y+m‖<ε):
    ∃k:Fin 3,((m=e1 ∧ k=0) ∨ (m=e3 ∧ k=2)) ∧
    letI:=S
    ∀(E:PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun p:M=>WithLp.ofLp (p:E3)) ∘ E.coord.symm
    ∃(F:ℂ→ℂ)(n:ℤ),n<0 ∧ MeromorphicAt F 0 ∧ meromorphicOrderAt F 0=n ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re=(E.coord.symm z:E3) k ∧ HasDerivAt F (immersionComplexCoefficient Y z k) z) ∧
      MeromorphicAt (fun z=>immersionComplexCoefficient Y z k) 0 ∧
      meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z k) 0=(n-1:ℤ):=by
  obtain ⟨k,which,coord,unbounded⟩:∃k:Fin 3,((m=e1 ∧ k=0) ∨ (m=e3 ∧ k=2)) ∧ (∀v:E3,inner ℝ m v=v k) ∧ ∀b:ℝ,∃p:M,b<(p:E3) k:=by
    rcases axis with rfl|rfl
    · refine ⟨0,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
      · intro v;rw [inner_eq_dot];change ![1,0,0] ⬝ᵥ WithLp.ofLp v=v 0;simp [dotProduct,Fin.sum_univ_three]
      · intro b;obtain ⟨q,eq⟩:=horizontal (b+1)
        refine ⟨⟨coordinateToEuclidean (s.position q),hs ▸ mem_range_self q⟩,?_⟩
        change b<s.position q 0;rw [eq];change b<b+1;linarith
    · refine ⟨2,Or.inr ⟨rfl,rfl⟩,?_,?_⟩
      · intro v;rw [real_inner_comm];exact inner_e3 v
      · intro b;obtain ⟨q,eq⟩:=vertical (b+1)
        refine ⟨⟨coordinateToEuclidean (s.position q),hs ▸ mem_range_self q⟩,?_⟩
        change b<s.position q 2;rw [eq];change b<b+1;linarith
  refine ⟨k,which,?_⟩
  let _:=S
  intro E he Y
  obtain ⟨merD,F,mer,law⟩:=off_axis_flattening_about_a_true_axis_forces_its_genuine_height_and_differential_to_be_meromorphic_in_the_original_puncture
    s hs normal hS horizontal vertical axis mu k coord tilt E he
  have hh:=any_unbounded_material_height_is_frequently_unbounded_in_its_genuine_puncture E (fun p:M=>(p:E3) k)
    ((_root_.PiLp.continuous_apply 2 _ k).comp continuous_subtype_val) unbounded F (law.mono fun _ e=>e.1)
  have neg:meromorphicOrderAt F 0<0:=by
    by_contra! nn
    obtain ⟨v,lim⟩:=tendsto_nhds_of_meromorphicOrderAt_nonneg mer nn
    obtain ⟨z,hi,lo⟩:=((hh (‖v‖+1)).and_eventually (lim.norm.eventually_lt_const (show ‖v‖<‖v‖+1 by linarith))).exists
    exact (lt_asymm hi lo)
  obtain ⟨n,e⟩:=WithTop.ne_top_iff_exists.mp neg.ne_top
  have nn:n<0:=by exact_mod_cast (e ▸ neg)
  have od:=meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=n) (by exact_mod_cast nn.ne : (n:ℂ) ≠ 0) e.symm
  have der:deriv F=ᶠ[𝓝[≠](0:ℂ)](fun z=>immersionComplexCoefficient Y z k):=law.mono fun _ h=>h.2.deriv
  exact ⟨F,n,nn,mer,e.symm,law,merD,(meromorphicOrderAt_congr der).symm.trans od⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_flattening_true_axis_has_a_genuine_primitive_pole_and_a_height_form_pole_of_order_at_least_two
