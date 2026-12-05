import TwoAxisHelicoid.PaperEveryDeepOriginalMaterialCircleHasArbitrarilyManyDistinctCrossingsOfEveryPrescribedPhysicalHeightPlaneAtHighConjugateValues
import TwoAxisHelicoid.PaperPrescribedNoFillRoundCollar
import TwoAxisHelicoid.PaperHalfspacePhysicalCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric MeasureTheory
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Directly for the specified original surface, a nonfillable end has one
genuine collar and simultaneous holomorphic completions of all physical
heights. On every sufficiently deep material circle, every fixed affine
plane has arbitrarily many material samples in each of the two opposite
tails of its same conjugate height, outside every prescribed spatial ball. -/
theorem every_nonfillable_original_surface_has_divergent_two_sided_conormal_plane_sections_on_every_deep_material_circle
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    letI:=S
    ∃(d:OpenPartialHomeomorph M ℂ)(r R t:ℝ)(F:E3→M→ℂ),0<r ∧ r<t ∧ t≤R ∧
      d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧ IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧
      Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r) ∧
      (∀m p,(F m p).re=inner ℝ (p:E3) m) ∧
      (∀m,AnalyticOnNhd ℂ (F m ∘ d.symm) {z:ℂ|r<‖z‖ ∧ ‖z‖<t}) ∧
      ∀m:E3,‖m‖=1→∀c A B:ℝ,∀n:ℕ,∀ᶠ ρ:ℝ in 𝓝[>] r,
        (∃q:Fin n→M,Injective q ∧ ∀k,q k∈d.source ∧ ‖d (q k)‖=ρ ∧ B<‖(q k:E3)‖ ∧
          inner ℝ (q k:E3) m=c ∧ A<(F m (q k)).im) ∧
        (∃q:Fin n→M,Injective q ∧ ∀k,q k∈d.source ∧ ‖d (q k)‖=ρ ∧ B<‖(q k:E3)‖ ∧
          inner ℝ (q k:E3) m=c ∧ (F m (q k)).im < -A):=by
  let _:=S
  let _:=hS.1
  obtain ⟨d,r,R,rp,rR,ad,core,target,rad,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  obtain ⟨K,ck,W,realPart,forms⟩:=actual_end_primitives_for_prescribed_induced_structure ⟨s,hs⟩ normal hS
  obtain ⟨b,rb,off⟩:=cofinal K ck
  let t:=min R b
  have rt:r<t:=lt_min rR rb
  have tr:t≤R:=min_le_left _ _
  let F(m:E3)(p:M):=∑k,(m k:ℂ)*W k p
  have phys(m:E3)(p:M):(F m p).re=inner ℝ (p:E3) m:=by
    simp only [F,PiLp.inner_apply,Real.inner_apply,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,realPart]
    exact Finset.sum_congr rfl fun k _=>mul_comm _ _
  have hol(m:E3):AnalyticOnNhd ℂ (F m ∘ d.symm) {z:ℂ|r<‖z‖ ∧ ‖z‖<t}:=by
    intro z hz
    have g:ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω (F m) (d.symm z):=
      contMDiffAt_finsetSum (fun k _=>contMDiffAt_const.mul (forms k _ (off z hz.1 (hz.2.trans_le (min_le_right _ _)))).1)
    have zt:z∈d.target:=by rw [target];exact ⟨hz.1,hz.2.trans_le tr⟩
    exact (contMDiffAt_iff_contDiffAt.mp (g.comp z (contMDiffAt_symm_of_mem_maximalAtlas ad zt))).analyticAt
  have neg(m:E3)(p:M):F (-m) p= -F m p:=by simp [F]
  have emb:IsEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  have side(m:E3)(unit:‖m‖=1)(c A B:ℝ)(n:ℕ):
      ∀ᶠ ρ:ℝ in 𝓝[>] r,∃q:Fin n→M,Injective q ∧ ∀k,q k∈d.source ∧ ‖d (q k)‖=ρ ∧ B<‖(q k:E3)‖ ∧
        inner ℝ (q k:E3) m=c ∧ A<(F m (q k)).im:=by
    obtain ⟨O,eq⟩:=exists_isometry_with_prescribed_third_coordinate m unit
    have h:=every_deep_original_collar_circle_meets_each_exact_physical_height_plane_at_arbitrarily_many_distinct_high_conjugate_points
      s hs j jp normal hS d rp rR ad target cofinal t rt tr O 0 (F m ∘ d.symm) (hol m)
      (fun z _ _=>by rw [sub_zero,eq];exact phys m _) c A B n
    filter_upwards [h] with ρ row
    obtain ⟨q,inj,sample⟩:=row
    refine ⟨q,inj,?_⟩
    intro k
    obtain ⟨src,rad,big,level,high⟩:=sample k
    exact ⟨src,rad,big,by simpa only [sub_zero,eq] using level,by simpa only [comp_apply,d.left_inv src] using high⟩
  refine ⟨d,r,R,t,F,rp,rt,tr,ad,core,target,rad,phys,hol,?_⟩
  intro m unit c A B n
  filter_upwards [side m unit c A B n,side (-m) (by simpa using unit) (-c) A B n] with ρ up down
  obtain ⟨q,ij,all⟩:=down
  refine ⟨up,q,ij,?_⟩
  intro k
  obtain ⟨src,size,big,level,low⟩:=all k
  rw [inner_neg_right,neg_inj] at level
  rw [neg,Complex.neg_im] at low
  exact ⟨src,size,big,level,by linarith⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonfillable_original_surface_has_divergent_two_sided_conormal_plane_sections_on_every_deep_material_circle

