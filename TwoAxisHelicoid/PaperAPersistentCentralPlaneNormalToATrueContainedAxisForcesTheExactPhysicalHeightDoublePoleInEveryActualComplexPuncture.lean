import TwoAxisHelicoid.PaperEveryGenuineMeromorphicAxialHeightPoleHasDegreeOneUnderPhysicalConeAttachmentAndOffAxisFlattening
import TwoAxisHelicoid.PaperEveryDistantPointInAnyFixedPositiveAxisConeJoinsTheTrueAxialRayInsideAProportionalUpperHalfspace
import TwoAxisHelicoid.PaperAPersistentCentralPlaneNormalToEitherContainedAxisForcesAGenuineHeightPoleInEveryOriginalPuncture
import TwoAxisHelicoid.PaperCompleteOriginalAxesHaveExactChordPathsAndTheOtherAxisStaysFar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- The actual height differential in the direction of a persistent true axial
central plane has a double pole in every conformal chart of the physical puncture. -/
theorem a_persistent_central_plane_perpendicular_to_a_true_axis_forces_a_simple_physical_height_and_exactly_double_height_differential_pole
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)
    (common:∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0):
    ∃k:Fin 3,((m=e1 ∧ k=0) ∨ (m=e3 ∧ k=2)) ∧
    letI:=T
    ∀(E:PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun p:M=>WithLp.ofLp (p:E3)) ∘ E.coord.symm
    ∃F:ℂ→ℂ,MeromorphicAt F 0 ∧ meromorphicOrderAt F 0=((-1:ℤ):WithTop ℤ) ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re=(E.coord.symm z:E3) k ∧ HasDerivAt F (immersionComplexCoefficient Y z k) z) ∧
      MeromorphicAt (fun z=>immersionComplexCoefficient Y z k) 0 ∧
      meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z k) 0=((-2:ℤ):WithTop ℤ):=by
  have fol:=a_persistent_central_plane_perpendicular_to_an_actual_contained_axis_forces_the_full_parallel_foliation_on_every_blowdown s hs normal hT horizontal vertical axis common
  have full:HasFullPuncturedFlatLevelsAtEveryOriginalScale s m:=by
    intro a ap sh
    obtain ⟨k,P,L,l,inc,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
    obtain ⟨_,_,levels⟩:=fol (a ∘ k) (sh.comp inc.tendsto_atTop) finer A org blow reg hits outside
    exact ⟨k,P,L,l,A,inc,finer,reg,hits,outside,fun x off=>⟨((levels _).2 x rfl off).1,(levels _).1⟩⟩
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have mu:‖m‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rcases axis with rfl|rfl
    · rw [e1,norm_coord_sq];norm_num
    · rw [e3,norm_coord_sq];norm_num
  have tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N y-m‖<ε ∨ ‖N y+m‖<ε:=by
    intro κ kp ε ep
    obtain ⟨R,rp,all⟩:=full_regular_levels_on_all_scales_force_uniform_original_flattening_outside_every_axial_cone s un orth m full kp ep
    exact ⟨R,rp,fun p large cone=>(all p large cone).2⟩
  let X:=coordinateToEuclidean ∘ s.position
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(p:s.carrier):(j p:E3)=X p:=rfl
  have line(t:ℝ):t • m∈s.image:=by
    obtain ⟨q,eq⟩:=all_scaled_genuine_axes_contain_their_entire_physical_lines s horizontal vertical axis (a:=1) zero_lt_one t
    refine ⟨q,?_⟩
    change coordinateToEuclidean (s.position q)=t • m
    rwa [one_smul] at eq
  let ray:=fun t:ℝ=>(⟨t • m,hs ▸ line t⟩:M)
  have rc:Continuous ray:=((continuous_id:Continuous (id:ℝ→ℝ)).smul (continuous_const:Continuous (fun _:ℝ=>m))).subtype_mk _
  have mark(t:ℝ):inner ℝ (ray t:E3) m=t:=by change inner ℝ (t • m) m=t;rw [real_inner_smul_left,real_inner_self_eq_norm_sq,mu,one_pow,mul_one]
  let b:=j.symm ∘ ray
  have bx(t:ℝ):X (b t)=t • m:=(jp _).symm.trans (congrArg Subtype.val (j.apply_symm_apply (ray t)))
  have cone:=in_every_fixed_positive_cone_all_distant_original_samples_join_the_real_axis_in_a_proportional_upper_halfspace s (m:=m)
    (fun a sh _ fi _ _ A o bl reg hits out=>let ⟨sg,_,levels⟩:=fol a sh fi A o bl reg hits out;⟨sg,fun c=>(levels c).1⟩) b bx
  have attach:∀κ>0,∃R>0,∀p:M,R≤‖(p:E3)‖→κ*‖(p:E3)‖ ≤ inner ℝ (p:E3) m→
      p∈connectedComponentIn {v:M|κ/2*‖(p:E3)‖ < inner ℝ (v:E3) m} (ray (inner ℝ (p:E3) m)):=by
    intro κ kp
    obtain ⟨R,rp,all⟩:=cone κ kp
    refine ⟨R,rp,?_⟩
    intro p far high
    let q:=j.symm p
    have eq:X q=(p:E3):=(jp q).symm.trans (congrArg Subtype.val (j.apply_symm_apply p))
    let h:=fun p:M=>inner ℝ (p:E3) m
    let U:={v:s.carrier|κ/2*‖(p:E3)‖ < inner ℝ (X v) m}
    have there:q∈connectedComponentIn U (b (h p)):=by
      have xf:R≤‖X q‖:=by rwa [eq]
      have xh:κ*‖X q‖ ≤ inner ℝ (X q) m:=by rwa [eq]
      have yes:=all q xf xh
      change q∈connectedComponentIn {v:s.carrier|κ/2*‖X q‖ < inner ℝ (X v) m} (b (inner ℝ (X q) m)) at yes
      rwa [eq] at yes
    have farPos:0<‖(p:E3)‖:=rp.trans_le far
    have start:b (h p)∈U:=by
      change κ/2*‖(p:E3)‖ < inner ℝ (X (b (h p))) m
      rw [bx,real_inner_smul_left,real_inner_self_eq_norm_sq,mu,one_pow,mul_one]
      exact (mul_lt_mul_of_pos_right (half_lt_self kp) farPos).trans_le high
    have inc:j '' U⊆{v:M|κ/2*‖(p:E3)‖ < inner ℝ (v:E3) m}:=by
      rintro _ ⟨v,hv,rfl⟩;change κ/2*‖(p:E3)‖ < inner ℝ (j v:E3) m;rwa [jp]
    have copied:=connectedComponentIn_mono _ inc (j.continuous.continuousOn.mapsTo_connectedComponentIn start there)
    simpa only [q,b,h,Function.comp_apply,j.apply_symm_apply] using copied
  obtain ⟨k,which,pole⟩:=the_flattening_true_axis_has_a_genuine_primitive_pole_and_a_height_form_pole_of_order_at_least_two s hs normal hT horizontal vertical axis mu tilt
  refine ⟨k,which,?_⟩
  let _:=T
  intro E atlas Y
  obtain ⟨F,n,neg,mer,ord,realh,merD,ordD⟩:=pole E atlas
  have coord(v:E3):inner ℝ v m=v k:=by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [real_inner_comm,inner_eq_dot];change ![1,0,0] ⬝ᵥ WithLp.ofLp v=v 0;simp [dotProduct,Fin.sum_univ_three]
    · exact inner_e3 v
  let d:=(-n).toNat
  have dn:(d:ℤ) = -n:=Int.toNat_of_nonneg (by omega)
  have dp:0<d:=by omega
  have degree:=every_genuine_meromorphic_axial_height_pole_has_degree_one_under_physical_cone_attachment_and_off_axis_flattening
    s hs j jp normal hT E atlas mu line ray rc mark attach tilt F mer dp (by rw [dn,neg_neg];exact ord)
    (realh.mono (fun z hz=>hz.1.trans (coord _).symm))
  have eq:n=(-1:ℤ):=by omega
  subst n
  exact ⟨F,mer,ord,realh,merD,ordD⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_persistent_central_plane_perpendicular_to_a_true_axis_forces_a_simple_physical_height_and_exactly_double_height_differential_pole
