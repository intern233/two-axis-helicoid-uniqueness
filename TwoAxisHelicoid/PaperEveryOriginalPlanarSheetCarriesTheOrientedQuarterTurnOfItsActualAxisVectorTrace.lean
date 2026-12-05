import TwoAxisHelicoid.PaperTheSignedPlanarCompanionCorrectionVanishesOverTheTrueAxis
import TwoAxisHelicoid.PaperMovingScalarObservationsWithFlatPatchLimitsSaturateAnyPhysicalLeafClosure
import TwoAxisHelicoid.PaperFlatRegularPointsControlAllNearbyBlowdownLeaves
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Raw spatial samples over any regular flat leaf have the prescribed
oriented conjugate profile, obtained by transporting their *own* centered
remainder to the axis. This argument does not assume the samples select a
single limiting material sheet or a convergent initial companion value. -/
theorem observed_planar_conjugate_remainders_on_all_original_sheets_have_the_exact_axis_limit
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a (l:Filter ℕ) (𝓝 0))
    {S P:Set E3}(A:BlowdownRegularAtlas s a l S P)(zero:(0:E3)∈S)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (rc:Continuous (coordinateToEuclidean ∘ R))(unitR:∀p,‖coordinateToEuclidean (R p)‖=1)
    (orthR:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c){x:E3}(xr:x∈P\S)
    (height:∀y∈A.leaf x,inner ℝ y m=c)(boundary:c • m∈closure (A.leaf x))
    (v:E3){h:ℝ}(axisLimit:∀q:ℕ→s.carrier,Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 (c • m)) →
      Tendsto (fun i=>inner ℝ v (a i • coordinateToEuclidean (Y (q i)))) (l:Filter ℕ) (𝓝 h))
    (q:ℕ→s.carrier)(cv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 x)):
    Tendsto (fun i=>originalSignedPlaneCompanionRemainder m v (a i) (s.position (q i)) (Y (q i)) (R (q i))) (l:Filter ℕ) (𝓝 h):=by
  let F:=fun i (p:s.carrier)=>originalSignedPlaneCompanionRemainder m v (a i) (s.position p) (Y p) (R p)
  let D:=fun i (p:s.carrier)=>F i p-F i (q i)
  have initial:Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 0):=by simpa only [D,sub_self] using (tendsto_const_nhds (f:=l.toFilter) (x:=(0:ℝ)))
  obtain ⟨w,cw,dw⟩:=vanishing_original_patch_differentials_carry_any_moving_scalar_limit_through_the_entire_leaf_closure
    s finer A regular hits outside xr D (by
      intro z _ Q p pin inside ε ep
      let y:=coordinateToEuclidean (Q.position p)
      have yr:y∈P\S:=A.leaf_subset_regular xr inside
      have yn:y≠0:=fun eq=>yr.2 (eq.symm ▸ zero)
      have close:=signed_original_planar_companion_remainders_have_jointly_vanishing_regular_plaque_differentials
        Q pin sh A.positive yn ck Y R rc law m v flat.1 (by
          intro η hp
          let n:=euclideanUnitChartNormal (A.patches y yr).position 0
          have sg:m=n ∨ m= -n:=A.given_normal_eq_chart_sign yr flat.1 (flat.2.2.2 y yr (height y inside) y (A.mem_leaf_self y))
          obtain ⟨ρ,rp,control⟩:=raw_uniform_nearby_unoriented_normals finer A yr regular hits outside (coordinateToEuclidean ∘ R) unitR orthR hp
          refine ⟨ρ,rp,control.mono ?_⟩
          intro i hi u near
          have sgn:=hi u near
          rcases sg with e|e
          · rw [e];exact sgn
          · rw [e,sub_neg_eq_add,←sub_eq_add_neg];exact sgn.symm) ε ep
      filter_upwards [close] with k hk
      change DifferentiableAt ℝ (fun z=>F k.1 (Q.parameter k.1 z)-F k.1 (q k.1)) k.2 ∧ _
      refine ⟨hk.1.sub_const _,?_⟩
      change ‖fderiv ℝ (fun z=>F k.1 (Q.parameter k.1 z)-F k.1 (q k.1)) k.2‖<ε
      rw [fderiv_sub_const];exact hk.2) 0 ⟨q,cv,initial⟩ _ boundary
  have result:=true_signed_material_plane_remainder_converges_to_the_original_axial_fiber_value a s.position Y R m v w cw (axisLimit w cw)
  change Tendsto (fun i=>F i (w i)-F i (q i)) (l:Filter ℕ) (𝓝 0) at dw
  have res:Tendsto (fun i=>F i (w i)) (l:Filter ℕ) (𝓝 h):=result
  simpa only [sub_sub_cancel,sub_zero,F] using res.sub dw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.observed_planar_conjugate_remainders_on_all_original_sheets_have_the_exact_axis_limit

