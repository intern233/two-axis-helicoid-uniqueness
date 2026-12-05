import TwoAxisHelicoid.PaperARealLinearAxialCompanionBoundForcesTheEntireRawFoliation
import TwoAxisHelicoid.PaperTrueAxialCentralPlanesGiveGlobalDiskParametersAndUnboundedSlicesForTheirVariableHeightLeaves

noncomputable section
namespace TwoAxisHelicoid.Paper.TrueCentralAxis

open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

theorem axial_gap_leaf_is_spatially_homeomorphic_to_a_conformal_disk    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(gap:t • m∉S):
    let x:=t • m
    let D:=A.leaf x
    trueMaterialAxisHalfTurn m '' D=D ∧ (∀ᶠ q in 𝓝 t,q • m∈D) ∧
    ∃ (e:RiemannUnitDisk≃ₜD) (W:ℂ→E3), (∀w,(e w:E3)=W (w:ℂ)) ∧
      ∀z∈ball (0:ℂ) 1,HarmonicAt W z ∧
        (inner ℝ (fderiv ℝ W z 1) (fderiv ℝ W z Complex.I)=0 ∧ ‖fderiv ℝ W z 1‖=‖fderiv ℝ W z Complex.I‖) ∧
        Injective (fderiv ℝ W z):=by
  subst M
  intro x D
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨xr,inv,single,near,_⟩:=raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical
    finer shrinks A blowup regular hits outside nc un orth axis fp conf gap
  refine ⟨inv,near,?_⟩
  have all:=true_axial_central_planes_admit_actual_global_harmonic_disk_parameters_and_unbounded_slices_on_every_gap_leaf
    s normal hS horizontal vertical finer shrinks A blowup regular hits outside axis fp
  have nz:inner ℝ m m≠0:=by rw [real_inner_self_eq_norm_sq,fp.1]; norm_num
  obtain ⟨δ,dp,ax⟩:=Metric.mem_nhds_iff.mp near
  let q:=t+δ/2
  have qb:q∈ball t δ:=by rw [mem_ball,Real.dist_eq];dsimp [q];rw [add_sub_cancel_left,abs_of_pos (half_pos dp)];exact half_lt_self dp
  have vary:∃y∈D,inner ℝ m y≠inner ℝ m x:=by
    refine ⟨q • m,ax qb,?_⟩
    change inner ℝ m (q • m)≠inner ℝ m (t • m)
    rw [real_inner_smul_right,real_inner_smul_right]
    exact fun e=> (ne_of_gt (lt_add_of_pos_right t (half_pos dp))) (mul_right_cancel₀ nz e)
  obtain ⟨_,disk,_⟩:=all x xr vary
  let _:=A.intrinsicLeafTopology xr
  obtain ⟨h,W,agree,geo⟩:=disk
  have im:=A.single_leaf_position_isEmbedding finer xr (fun y hy=>regular y hy.2) hits _ nc un orth single
  have rng:range (IntrinsicBlowdownLeaf.position (A:=A) (x:=x))=D:=by
    ext y
    exact ⟨fun ⟨q,eq⟩=>eq ▸ q.mem_leaf,fun hy=>⟨⟨y,hy⟩,rfl⟩⟩
  exact ⟨h.trans (im.toHomeomorph.trans (Homeomorph.setCongr rng)),W,agree,geo⟩

open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ComplexConjugate ContDiff Manifold

theorem raw_real_axis_gap_is_an_exact_schwarz_diameter    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(gap:t • m∉S):
    Nonempty (TrueAxisDiameterParameter (A.leaf (t • m)) m t (connectedComponentIn {c:ℝ|c • m∉S} t)):=by
  classical
  let D:=A.leaf (t • m)
  let J:=connectedComponentIn {c:ℝ|c • m∉S} t
  have hh(q:ℝ):inner ℝ (q • m) m=q:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,fp.1];ring
  obtain ⟨inv,near,j,W,agree,geo⟩:=axial_gap_leaf_is_spatially_homeomorphic_to_a_conformal_disk s horizontal vertical
    finer shrinks A blowup regular hits outside hs normal hS axis fp conf gap
  obtain ⟨δ,dp,small⟩:=Metric.mem_nhds_iff.mp near
  let q:=t+δ/2
  have tq:t<q:=lt_add_of_pos_right _ (half_pos dp)
  have qb:q∈ball t δ:=by rw [mem_ball,Real.dist_eq];dsimp [q];rw [add_sub_cancel_left,abs_of_pos (half_pos dp)];exact half_lt_self dp
  have fix(c:ℝ):trueMaterialAxisHalfTurn m (c • m)=c • m:=by rw [map_smul,(true_axis_half_turn_acts_on_positions_and_conormal_cross_products axis).1]
  have different:t • m≠q • m:=fun e=>tq.ne ((hh t).symm.trans ((congrArg (fun y:E3=>inner ℝ y m) e).trans (hh q)))
  obtain ⟨F,fm,_,fa,pos,u,hu,v,hv,uv,up,vq,fu,fv⟩:=equivariant_disk_parameter_for_actual_true_axial_rotation
    axis inv j W agree geo (A.mem_leaf_self _) (small qb) (fix t) (fix q) different
  obtain ⟨P,Q,pm,qm,pa,qa,inverse,p0,⟨r,hr,pr⟩,refl⟩:=two_fixed_points_normalize_an_antiholomorphic_disk_to_conjugation fm fa hu hv uv fu fv
  have wi:InjOn W complexUnitDisk:=by
    intro b hb c hc eq
    have e:j ⟨b,hb⟩=j ⟨c,hc⟩:=Subtype.ext ((agree ⟨b,hb⟩).trans (eq.trans (agree ⟨c,hc⟩).symm))
    exact congrArg Subtype.val (j.injective e)
  have pi:InjOn P complexUnitDisk:=fun z hz b hb eq=>(inverse z hz).1.symm.trans ((congrArg Q eq).trans (inverse b hb).1)
  have cc{z:ℂ}(hz:z∈complexUnitDisk):conj z∈complexUnitDisk:=by simpa using hz
  have reflects(z:ℂ)(hz:z∈complexUnitDisk):trueMaterialAxisHalfTurn m (W (P z))=W (P (conj z)):=
    (pos _ (pm hz)).symm.trans (congrArg W (refl _ hz))
  have axial(z:ℂ)(hz:z∈complexUnitDisk):W (P z)=inner ℝ (W (P z)) m • m ↔ z.im=0:=by
    rw [←true_axial_rotation_fixes_exactly_its_own_line axis,reflects _ hz]
    constructor
    · intro e
      have e':conj z=z:=pi (cc hz) hz (wi (pm (cc hz)) (pm hz) e)
      have imag:=congrArg Complex.im e'
      simp only [Complex.conj_im] at imag
      linarith
    · intro imag
      have e:conj z=z:=Complex.ext (by simp) (by simp [imag])
      rw [e]
  refine ⟨⟨j,W,agree,geo,P,Q,pm,qm,pa,qa,inverse,p0 ▸ up,⟨r,hr,q,tq,pr ▸ vq⟩,reflects,axial,?_⟩⟩
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨xr,_,_,_,_⟩:=raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A blowup regular hits outside
    nc un orth axis fp conf gap
  have avoid:=raw_leaf_at_a_gap_height_cannot_reach_any_singular_height s horizontal vertical finer shrinks A blowup regular hits outside
    nc un orth axis fp conf xr.1 (by simpa only [hh] using gap)
  let h:=fun y:E3=>inner ℝ y m
  have pre:IsPreconnected (h '' D):=(A.leaf_isConnected _).isPreconnected.image _ (continuous_id.inner continuous_const).continuousOn
  have sub:h '' D⊆{c:ℝ|c • m∉S}:=fun _ ⟨y,hy,eq⟩=>eq ▸ (avoid y hy).1
  have base:t∈h '' D:=⟨_,A.mem_leaf_self _,hh t⟩
  have len(s':ℝ):((s':ℂ)∈complexUnitDisk) ↔ s'∈Ioo (-1:ℝ) 1:=by simp [complexUnitDisk,abs_lt]
  ext y
  constructor
  · rintro ⟨b,hb,rfl⟩
    have hz:((b:ℂ)∈complexUnitDisk):=(len _).2 hb
    have yd:W (P (b:ℂ))∈D:=(agree ⟨_,pm hz⟩) ▸ (j ⟨_,pm hz⟩).property
    exact ⟨_,pre.subset_connectedComponentIn base sub (mem_image_of_mem h yd),((axial _ hz).2 (by simp)).symm⟩
  · rintro ⟨c,hc,rfl⟩
    have cd:=raw_full_connected_axis_gap_is_contained_in_one_leaf s horizontal vertical finer shrinks A blowup regular hits outside
      nc un orth axis fp conf gap c hc
    let w:=j.symm ⟨c • m,cd⟩
    let z:=Q (w:ℂ)
    have wz:W (P z)=c • m:=by dsimp [z];rw [(inverse _ w.property).2];exact (agree w).symm.trans (congrArg Subtype.val (j.apply_symm_apply _))
    have realz:z.im=0:=(axial z (qm w.property)).1 (by rw [wz,hh])
    have eq:(z.re:ℂ)=z:=Complex.ext (by simp) (by simp [realz])
    exact ⟨z.re,(len _).1 (by rw [eq];exact qm w.property),(congrArg (fun b:ℂ=>W (P b)) eq).trans wz⟩

end TwoAxisHelicoid.Paper.TrueCentralAxis
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.axial_gap_leaf_is_spatially_homeomorphic_to_a_conformal_disk
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.raw_real_axis_gap_is_an_exact_schwarz_diameter
