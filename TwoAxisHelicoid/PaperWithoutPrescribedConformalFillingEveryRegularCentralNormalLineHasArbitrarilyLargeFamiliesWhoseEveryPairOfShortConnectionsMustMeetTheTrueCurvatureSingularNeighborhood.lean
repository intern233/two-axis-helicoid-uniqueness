import TwoAxisHelicoid.PaperWithoutConformalFillingShortPathsBetweenArbitrarilyLargeOppositeGroupsOfSheetsOnTheSameMovingNormalLineMustApproachActualBlowdownSingularities
import TwoAxisHelicoid.PaperOnTheIdealCircleOfEveryNondegenerateOriginalCollarArbitrarilyLargeFiniteFamiliesHaveOneCommonStrictAngularSeparation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal NNReal unitInterval
/-- Arbitrarily many sheets over exactly the same normal line are pairwise
inaccessible outside the true singular neighborhood at every prescribed
bounded path cost, however thin the prescribed height interval. -/
theorem failure_of_the_prescribed_filling_forces_unbounded_pairwise_separation_of_exact_original_normal_fiber_sheets_outside_every_singular_neighborhood
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {P L:Set E3}(A:BlowdownRegularAtlas s a l P L)(origin:(0:E3)∈P)
    (blow:∀x∈P,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0)(K:Set E3)(ck:IsCompact K)
    (plane:∀x∈K,inner ℝ x m=0 ∧ x∉P)(W:Set E3)(opW:IsOpen W)(inc:P⊆W)
    {ε:ℝ}(ep:0<ε)(B:ℝ≥0):

    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀n:ℕ,∃O:Set E3,IsOpen O ∧ K⊆O ∧ ∀ᶠ i in (l:Filter ℕ),∀y∈O,
      ∃(b:Fin n→ℝ)(p:Fin n→s.carrier),Injective b ∧
        (∀v,|b v|<ε ∧ X i (p v)=y+b v • m) ∧
        ∀v w,v≠w→∀γ:C(unitInterval,s.carrier),γ 0=p v→γ 1=p w→
          eVariationOn (X i ∘ γ) univ≤(B:ℝ≥0∞)→∃u,X i (γ u)∈W:=by
  classical
  intro X n
  let _:=S
  have emb:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  obtain ⟨d,r,R,rp,rr,atlas,core,target,lim,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  obtain ⟨A₀,rad⟩:=ck.isBounded.exists_norm_le
  let H:=max A₀ 0+1
  have bound(x:E3)(hx:x∈K):‖x‖<H:=(rad x hx).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))
  let C:=closedBall (0:E3) (H+ε+B)∩Wᶜ
  have cc:IsCompact C:=(isCompact_closedBall _ _).inter_right opW.isClosed_compl
  obtain ⟨u,δ,dp,gap⟩:=each_positive_round_end_circle_has_arbitrarily_large_finite_families_separated_by_a_positive_distance rp n
  obtain ⟨O,op,sub,many⟩:=all_moving_ideal_angles_have_unbounded_multiplicity_on_all_moving_original_normal_fibers_near_a_regular_compact_central_plane_piece s hs normal hS j jp d rp rr atlas target cofinal core lim fine shr A origin blow reg hits off flat K ck plane ep dp
  have held:=original_rectifiable_paths_in_compact_regular_region_keep_ideal_angle s hs j jp normal hS d atlas core rp target lim A.positive (shr.mono_left fine) cc (fun x h e=>h.2 (inc (e ▸ origin))) (by
    intro x hx
    obtain ⟨V,nv,B,bd⟩:=reg x (fun px=>hx.2 (inc px))
    exact ⟨V,nv,B,fine bd⟩) B dp
  refine ⟨O∩ball (0:E3) H,op.inter isOpen_ball,fun x hx=>⟨sub hx,mem_ball_zero_iff.mpr (bound x hx)⟩,?_⟩
  filter_upwards [many 1,held] with i count small
  intro y hy
  have each(v:Fin n):∃b:ℝ,∃q:s.carrier,|b|<ε ∧ X i q=y+b • m ∧ dist (d (j q)) (u v:ℂ)<δ:=by
    obtain ⟨F,fc,hit⟩:=count y hy.1 (u v)
    obtain ⟨b,mem⟩:=Finset.card_pos.mp (show 0<F.card by omega)
    obtain ⟨sz,q,eq,_,close⟩:=hit b mem
    exact ⟨b,q,sz,eq,close⟩
  choose b p point using each
  have apart(v w:Fin n)(ne:v≠w):δ<dist (d (j (p v))) (d (j (p w))):=by
    have h:=gap v w ne
    have nearv:dist (u v:ℂ) (d (j (p v)))<δ:=by rw [dist_comm];exact (point v).2.2
    have nearw:= (point w).2.2
    linarith only [h,nearv,nearw,dp,dist_triangle (u v:ℂ) (d (j (p v))) (u w:ℂ),dist_triangle (d (j (p v))) (d (j (p w))) (u w:ℂ)]
  have inj:Injective b:=by
    intro v w eq
    by_contra ne
    have same:X i (p v)=X i (p w):=by rw [(point v).2.1,(point w).2.1,eq]
    have peq:p v=p w:=emb.injective (smul_right_injective E3 (A.positive i).ne' same)
    have sep:=apart v w ne
    rw [peq,dist_self] at sep
    linarith only [dp,sep]
  refine ⟨b,p,inj,fun v=>⟨(point v).1,(point v).2.1⟩,?_⟩
  intro v w ne γ src dst short
  by_contra! misses
  have fit(u:unitInterval):X i (γ u)∈C:=by
    refine ⟨mem_closedBall_zero_iff.mpr ?_,misses u⟩
    have hb:|b v|<ε ∧ X i (p v)=y+b v • m:=⟨(point v).1,(point v).2.1⟩
    have start:‖X i (γ 0)‖≤H+ε:=by
      rw [src,hb.2]
      have tri:=norm_add_le y (b v • m)
      rw [norm_smul,Real.norm_eq_abs,flat.1,mul_one] at tri
      linarith only [tri,hb.1,mem_ball_zero_iff.mp hy.2]
    have ed:edist (X i (γ u)) (X i (γ 0))≤(B:ℝ≥0∞):=(eVariationOn.edist_le (X i ∘ γ) (mem_univ u) (mem_univ 0)).trans short
    have step:dist (X i (γ u)) (X i (γ 0))≤B:=by
      rw [edist_dist] at ed
      have eb:ENNReal.ofReal (B:ℝ)=(B:ℝ≥0∞):=by simp
      exact (ENNReal.ofReal_le_ofReal_iff B.property).mp (eb ▸ ed)
    linarith only [dist_triangle (X i (γ u)) (X i (γ 0)) 0,dist_zero_right (X i (γ u)),dist_zero_right (X i (γ 0)),step,start]
  have osc:=small γ short fit 0 1
  rw [src,dst] at osc
  exact (apart v w ne).not_gt osc
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.failure_of_the_prescribed_filling_forces_unbounded_pairwise_separation_of_exact_original_normal_fiber_sheets_outside_every_singular_neighborhood
