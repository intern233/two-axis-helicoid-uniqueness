import TwoAxisHelicoid.PaperEveryPhysicalProjectionOfTheCompleteOriginalConjugateVectorHasLinearGrowth
import TwoAxisHelicoid.PaperTheWholeOriginalConjugateVectorHasACompactCutoffPreservingItsExactPhysicalEndLaw
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- The complete vector of a genuine physical conjugate on the original
two-axis end is bounded by one ambient linear function at infinity. Its
three components share one bound and one physical radius. -/
theorem the_entire_original_end_conjugate_vector_of_a_nonfillable_two_axis_surface_has_at_most_linear_ambient_growth
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃U:ChartedSpace ℂ (OnePoint M),letI:=U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    :∃C>0,∃D>0,∀q,D≤‖coordinateToEuclidean (s.position q)‖ →
      ‖coordinateToEuclidean (Y q)‖≤C*(1+‖coordinateToEuclidean (s.position q)‖):=by
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨m,axis,_,all⟩:=no_fill_one_true_axis_contains_every_raw_blowdown_singularity s hs normal hT no horizontal vertical
  obtain ⟨_,Z,D,dp,_,_,_,eq,localBound,_,_⟩:=the_entire_true_material_conjugate_has_a_locally_bounded_vector_cutoff_with_unchanged_end_differentials
    s ck Y R law
  have each(i:Fin 3):∃C:ℝ,∀q:s.carrier,|Z q i|≤C*(1+‖X q‖):=by
    let n:E3:=EuclideanSpace.single i 1
    have un:‖n‖=1:=by simp [n]
    have ev(q:s.carrier):inner ℝ n (coordinateToEuclidean (Z q))=Z q i:=by
      rw [show n=EuclideanSpace.single i 1 from rfl,EuclideanSpace.inner_single_left,map_one,one_mul];rfl
    apply no_fill_every_physical_projection_of_the_whole_true_conjugate_has_global_linear_growth_after_core_cutoff
      s hs normal hT no horizontal vertical axis (fun a sh _ finer _ _ A org blow reg hits out=>(all a sh finer A org blow reg hits out).1)
      ck Y R law n (fun q=>Z q i) _ (D:=D) _
    · intro B
      obtain ⟨C,cap⟩:=localBound B
      exact ⟨C,fun q h=>by
        rw [←ev];exact (abs_real_inner_le_norm n (coordinateToEuclidean (Z q))).trans (by rw [un,one_mul];exact cap q h)⟩
    · intro q h;rw [←ev,eq q h]
  choose c cap using each
  let C:=1+∑i:Fin 3,|c i|
  have cp:0<C:=by dsimp [C];positivity
  have hi(i:Fin 3):c i≤C:=by
    have h:|c i|≤∑j:Fin 3,|c j|:=Finset.single_le_sum (f:=fun j:Fin 3=> |c j|) (fun j _=>abs_nonneg _) (Finset.mem_univ i)
    dsimp [C];linarith only [h,le_abs_self (c i)]
  let b:=1+‖coordinateToEuclidean‖*C
  have bp:0<b:=by dsimp [b];positivity
  refine ⟨b,bp,D,dp,?_⟩
  intro q h
  have bnd:‖Z q‖≤C*(1+‖X q‖):=(pi_norm_le_iff_of_nonneg (mul_nonneg cp.le (by positivity))).mpr fun i=>(cap i q).trans
    (mul_le_mul_of_nonneg_right (hi i) (by positivity))
  rw [←eq q h]
  calc ‖coordinateToEuclidean (Z q)‖≤‖coordinateToEuclidean‖*‖Z q‖:=coordinateToEuclidean.le_opNorm _
       _≤‖coordinateToEuclidean‖*(C*(1+‖X q‖)):=mul_le_mul_of_nonneg_left bnd (norm_nonneg _)
       _≤b*(1+‖X q‖):=by dsimp only [b];nlinarith only [norm_nonneg (X q)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_original_end_conjugate_vector_of_a_nonfillable_two_axis_surface_has_at_most_linear_ambient_growth

