import TwoAxisHelicoid.PaperFailureOfThePrescribedFillingForcesArbitrarilyManyMutuallyInaccessibleOriginalNormalFiberSheetsAtEveryMovingRegularCentralPlaneBasepoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal NNReal unitInterval
/-- At each moving regular central basepoint, two arbitrarily large families
of almost coincident sheets can be joined by a bounded length path only
through the prescribed neighborhood of the true curvature singularities.
There is no confinement assumption on the path. -/
theorem without_a_filling_every_bounded_length_material_path_between_two_arbitrarily_large_groups_on_each_moving_normal_fiber_visits_the_singular_neighborhood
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
    ∃O:Set E3,IsOpen O ∧ K⊆O ∧ ∀n:ℕ,∀ᶠ i in (l:Filter ℕ),∀y∈O,
      ∃F G:Finset ℝ,∃p:F→s.carrier,∃q:G→s.carrier,
        F.card=n ∧ G.card=n ∧ Disjoint F G ∧
        (∀b:F,|b.val|<ε ∧ X i (p b)=y+b.val • m) ∧
        (∀b:G,|b.val|<ε ∧ X i (q b)=y+b.val • m) ∧
        ∀b:F,∀t:G,∀γ:C(unitInterval,s.carrier),γ 0=p b→γ 1=q t→eVariationOn (X i ∘ γ) univ≤(B:ℝ≥0∞)→
          ∃u,X i (γ u)∈W:=by
  classical
  intro X
  obtain ⟨A₀,rad⟩:=ck.isBounded.exists_norm_le
  let H:=max A₀ 0+1
  have bound(x:E3)(hx:x∈K):‖x‖<H:=(rad x hx).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))
  let C:=closedBall (0:E3) (H+ε+B)∩Wᶜ
  have cc:IsCompact C:=(isCompact_closedBall _ _).inter_right opW.isClosed_compl
  obtain ⟨O,op,sub,all⟩:=failure_of_the_prescribed_filling_forces_arbitrarily_many_cross_inaccessible_material_sheets_on_every_moving_normal_fiber_of_each_regular_central_plane_piece s hs normal hS no fine shr A origin blow reg hits off flat K C ck cc plane (fun _ hx hs=>hx.2 (inc hs)) ep B
  refine ⟨O∩ball (0:E3) H,op.inter isOpen_ball,fun x hx=>⟨sub hx,mem_ball_zero_iff.mpr (bound x hx)⟩,?_⟩
  intro n
  filter_upwards [all n] with i batch
  intro y hy
  obtain ⟨F,G,p,q,fc,gc,dis,ps,qs,paths⟩:=batch y hy.1
  refine ⟨F,G,p,q,fc,gc,dis,ps,qs,?_⟩
  intro b t γ src dst short
  by_contra! misses
  apply (paths b t γ src dst _).not_ge short
  intro u
  refine ⟨mem_closedBall_zero_iff.mpr ?_,misses u⟩
  have hb:|b.val|<ε ∧ X i (p b)=y+b.val • m:=ps b
  have start:‖X i (γ 0)‖≤H+ε:=by
    rw [src,hb.2]
    have tri:=norm_add_le y (b.val • m)
    rw [norm_smul,Real.norm_eq_abs,flat.1,mul_one] at tri
    linarith only [tri,hb.1,mem_ball_zero_iff.mp hy.2]
  have ed:edist (X i (γ u)) (X i (γ 0))≤(B:ℝ≥0∞):=(eVariationOn.edist_le (X i ∘ γ) (mem_univ u) (mem_univ 0)).trans short
  have step:dist (X i (γ u)) (X i (γ 0))≤B:=by
    rw [edist_dist] at ed
    have eb:ENNReal.ofReal (B:ℝ)=(B:ℝ≥0∞):=by simp
    exact (ENNReal.ofReal_le_ofReal_iff B.property).mp (eb ▸ ed)
  linarith only [dist_triangle (X i (γ u)) (X i (γ 0)) 0,dist_zero_right (X i (γ u)),dist_zero_right (X i (γ 0)),step,start]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.without_a_filling_every_bounded_length_material_path_between_two_arbitrarily_large_groups_on_each_moving_normal_fiber_visits_the_singular_neighborhood
