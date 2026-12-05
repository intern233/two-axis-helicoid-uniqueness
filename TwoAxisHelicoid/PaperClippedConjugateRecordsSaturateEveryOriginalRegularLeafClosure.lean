import TwoAxisHelicoid.PaperFasterConjugateRenormalizationAnnihilatesEveryRegularMaterialDifferential
import TwoAxisHelicoid.PaperMovingScalarObservationsWithFlatPatchLimitsSaturateAnyPhysicalLeafClosure
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem original_observations_agree_beyond_a_ball_at_every_nonzero_shrinking_limit
    {Q G ι:Type*}{l:Filter ι}(X:Q→E3){f g:Q→G}{D:ℝ}(eq:∀p,D≤‖X p‖ → f p=g p)
    {a:ι→ℝ}(pos:∀i,0<a i)(sh:Tendsto a l (𝓝 0)){q:ι→Q}{x:E3}(nz:x≠0)
    (cv:Tendsto (fun i=>a i • X (q i)) l (𝓝 x)):∀ᶠ i in l,f (q i)=g (q i):=by
  have bd:Tendsto (fun i=>a i*D) l (𝓝 0):=by simpa only [zero_mul] using sh.mul_const D
  filter_upwards [bd.eventually_lt cv.norm (norm_pos_iff.mpr nz)] with i bound
  apply eq
  rw [norm_smul,Real.norm_of_nonneg (pos i).le] at bound
  by_contra! bad
  exact bound.not_ge (mul_le_mul_of_nonneg_left bad.le (pos i).le)

/-- Every attained faster-rescaled conjugate value extends to the entire
closure of its regular leaf, even at the origin where only the bounded
cutoff is controlled. Equality with the true conjugate is needed only
outside a fixed physical ball. -/
theorem all_clipped_faster_original_companion_labels_saturate_every_regular_leaf_closure
    (s:PaperSurface){a b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    (sh:Tendsto a (l:Filter ℕ) (𝓝 0))(fast:Tendsto b (l:Filter ℕ) (𝓝 0))
    {S P:Set E3}(A:BlowdownRegularAtlas s a l S P)(zero:(0:E3)∈S)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (m:E3)(F:s.carrier→ℝ){D:ℝ}(eq:∀p,D≤‖coordinateToEuclidean (s.position p)‖ → F p=inner ℝ m (coordinateToEuclidean (Y p)))
    {x:E3}(xr:x∈P\S)(u:ℝ):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let W:=fun i (p:s.carrier)=>b i*(a i*F p)
    (∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 x) ∧ Tendsto (fun i=>W i (q i)) (l:Filter ℕ) (𝓝 u)) →
    ∀y∈closure (A.leaf x),∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 y) ∧
      Tendsto (fun i=>W i (q i)) (l:Filter ℕ) (𝓝 u):=by
  intro X W first
  let _ : Nonempty s.carrier:=by obtain ⟨q,_⟩:=first;exact ⟨q 0⟩
  let G:=fun i (p:s.carrier)=>b i*inner ℝ m (a i • coordinateToEuclidean (Y p))
  have marks {y:E3}(yn:y≠0)(q:ℕ→s.carrier)(cv:Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 y)):
      ∀ᶠ i in (l:Filter ℕ),W i (q i)=G i (q i):=by
    filter_upwards [original_observations_agree_beyond_a_ball_at_every_nonzero_shrinking_limit
      (coordinateToEuclidean ∘ s.position) eq A.positive sh yn cv] with i atY
    dsimp [W,G];rw [atY,real_inner_smul_right];rfl
  obtain ⟨q,cq,mq⟩:=first
  have orig:Tendsto (fun i=>G i (q i)) (l:Filter ℕ) (𝓝 u):=mq.congr' (marks (y:=x) (fun e=>xr.2 (e.symm ▸ zero)) q cq)
  have prop:=vanishing_original_patch_differentials_carry_any_moving_scalar_limit_through_the_entire_leaf_closure
    s finer A regular hits outside xr G (by
      intro v _ Q w hw mem
      have ry:=A.leaf_subset_regular xr mem
      exact faster_renormalization_annihilates_every_original_regular_plaque_differential Q hw sh A.positive fast
        (fun e=>ry.2 (e.symm ▸ zero)) ck Y R law m) u ⟨q,cq,orig⟩
  let B:Set E3:={y|∃p:ℕ→s.carrier,Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 y) ∧
    Tendsto (fun i=>W i (p i)) (l:Filter ℕ) (𝓝 u)}
  have closed:IsClosed B:=positions_with_a_fixed_limit_of_index_dependent_observations_are_closed l finer X W u
  apply closure_minimal _ closed
  intro y inside
  obtain ⟨p,cp,op⟩:=prop y (subset_closure inside)
  refine ⟨p,cp,op.congr' ((marks (y:=y) (fun e=>(A.leaf_subset_regular xr inside).2 (e.symm ▸ zero)) p cp).mono fun i hi=>hi.symm)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_observations_agree_beyond_a_ball_at_every_nonzero_shrinking_limit
#print axioms TwoAxisHelicoid.Paper.all_clipped_faster_original_companion_labels_saturate_every_regular_leaf_closure

