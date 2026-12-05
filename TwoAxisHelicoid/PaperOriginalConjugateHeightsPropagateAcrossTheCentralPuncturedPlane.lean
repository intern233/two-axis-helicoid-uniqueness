import TwoAxisHelicoid.PaperMovingScalarObservationsWithFlatPatchLimitsSaturateAnyPhysicalLeafClosure
import TwoAxisHelicoid.PaperFlatUnorientedNormalsAnnihilateTheOriginalConjugateHeightDifferential
import TwoAxisHelicoid.PaperFlatRegularPointsControlAllNearbyBlowdownLeaves
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- Moving conjugate heights propagate over flat leaves at every height,
including the plane through the compact core after dilation. -/
theorem original_moving_conjugate_heights_propagate_on_a_regular_flat_leaf_away_from_the_core
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    (sh:Tendsto a (l:Filter ℕ) (𝓝 0)){S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (unit:∀p,‖coordinateToEuclidean (R p)‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v = -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖ =
          ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {m:E3}{c:ℝ}(origin:(0:E3)∈S)(flat:IsFlatBlowdownPlane A m c)
    {x:E3}(xr:x∈P\S)(level:∀y∈A.leaf x,inner ℝ y m=c)(b:ℕ→ℝ)(u:ℝ):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let D:=fun i (p:s.carrier)=>inner ℝ m (a i • coordinateToEuclidean (Y p))-b i
    (∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 x) ∧ Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 u)) →
    ∀y∈closure (A.leaf x),∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 y) ∧
      Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 u):=by
  intro X D
  apply vanishing_original_patch_differentials_carry_any_moving_scalar_limit_through_the_entire_leaf_closure s finer A regular hits outside xr D _ u
  intro v _ Q w hw hleaf ε ep
  let y:=coordinateToEuclidean (Q.position w)
  have yr:=A.leaf_subset_regular xr hleaf
  have yy:inner ℝ y m=c:=level y hleaf
  have outsideS:y∉S:=yr.2
  have away:y≠0:=fun e=>outsideS (e.symm ▸ origin)
  have grad:=flat_unoriented_normals_force_joint_decay_of_original_conjugate_height_gradient Q hw sh A.positive away ck Y R law m
  have sign:∀ε>0,∃ρ>0,∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,
      dist (a i • coordinateToEuclidean (s.position q)) y<ρ →
      ‖coordinateToEuclidean (R q)-m‖<ε ∨ ‖coordinateToEuclidean (R q)+m‖<ε:=by
    intro δ dp
    let n:=euclideanUnitChartNormal (A.patches y yr).position 0
    have sg:m=n ∨ m= -n:=A.given_normal_eq_chart_sign yr flat.1 (flat.2.2.2 y yr yy y (A.mem_leaf_self y))
    obtain ⟨ρ,rp,control⟩:=raw_uniform_nearby_unoriented_normals finer A yr regular hits outside (coordinateToEuclidean ∘ R) unit orth dp
    refine ⟨ρ,rp,control.mono ?_⟩
    intro i hi q near
    have sgn:=hi q near
    rcases sg with e|e
    · rw [e];exact sgn
    · rw [e,sub_neg_eq_add,←sub_eq_add_neg];exact sgn.symm
  filter_upwards [grad sign ε ep] with k hk
  exact ⟨hk.1.sub_const _,by simpa only [D,fderiv_sub_const] using hk.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_moving_conjugate_heights_propagate_on_a_regular_flat_leaf_away_from_the_core
