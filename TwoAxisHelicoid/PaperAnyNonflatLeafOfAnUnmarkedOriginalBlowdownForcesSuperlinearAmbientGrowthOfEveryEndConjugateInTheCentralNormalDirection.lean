import TwoAxisHelicoid.PaperEveryNonflatLeafOfAnyUnmarkedBlowdownForcesAnEntireActualPlaneWhereEveryOriginalConjugateHeightDifferenceOccursAtEveryPairOfPrescribedSpatialPoints
import TwoAxisHelicoid.PaperClippedConjugateRecordsSaturateEveryOriginalRegularLeafClosure
import TwoAxisHelicoid.PaperAnActualMaterialAxialConjugateHasABoundedOnCompactSetsGlobalCutoff
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- After any change of values over a fixed compact spatial ball, the
actual scalar conjugate attached to any nonflat leaf of a primary raw
blowdown still violates every linear spatial growth envelope. -/
theorem any_nonflat_leaf_of_an_arbitrary_unmarked_original_blowdown_forces_superlinear_ambient_growth_for_every_cutoff_of_its_original_scalar_conormal_height
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (F:s.carrier→ℝ){B:ℝ}(eq:∀p,B≤‖coordinateToEuclidean (s.position p)‖ → F p=inner ℝ n (coordinateToEuclidean (Y p))):
    ¬∃C:ℝ,∀p:s.carrier,|F p|≤C*(1+‖coordinateToEuclidean (s.position p)‖):=by
  rintro ⟨C,growth⟩
  obtain ⟨c,fc,pairs⟩:=every_nonflat_leaf_of_an_arbitrary_original_blowdown_has_a_genuine_flat_plane_on_which_every_prescribed_material_companion_height_difference_is_attained_at_every_pair_of_spatial_points
    s finer sh A blow regular hits outside central yr gap K Y R ck rc ru ro companion
  obtain ⟨x,xr,xc⟩:=fc.2.2.1
  have origin:=the_origin_is_a_curvature_singularity_of_every_actual_shrinking_blowdown_of_every_unmarked_original_minimal_punctured_torus s A.positive sh regular
  have nx:x≠0:=fun e=>xr.2 (e ▸ origin)
  obtain ⟨p,b,pc,bc,cv⟩:=pairs x xc x xc (2*C*‖x‖+1)
  let X:=coordinateToEuclidean ∘ s.position
  let α:Filter ℕ:=l
  have small:Tendsto a α (𝓝 0):=sh.mono_left finer
  have bound(i:ℕ)(q:s.carrier):|a i*F q|≤C*(a i+‖a i • X q‖):=by
    rw [abs_mul,abs_of_pos (A.positive i),norm_smul,Real.norm_of_nonneg (A.positive i).le]
    exact (mul_le_mul_of_nonneg_left (growth q) (A.positive i).le).trans_eq (by dsimp only [X,Function.comp_apply];ring)
  have first:∀ᶠ i in α,F (p i)=inner ℝ n (coordinateToEuclidean (Y (p i))):=original_observations_agree_beyond_a_ball_at_every_nonzero_shrinking_limit X eq A.positive small nx pc
  have second:∀ᶠ i in α,F (b i)=inner ℝ n (coordinateToEuclidean (Y (b i))):=original_observations_agree_beyond_a_ball_at_every_nonzero_shrinking_limit X eq A.positive small nx bc
  have obs:Tendsto (fun i=>a i*F (p i)-a i*F (b i)) α (𝓝 (2*C*‖x‖+1)):=by
    apply cv.congr'
    filter_upwards [first,second] with i hp hb
    rw [hp,hb,inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm n (coordinateToEuclidean (Y (p i))),real_inner_comm n (coordinateToEuclidean (Y (b i)))]
  have right:Tendsto (fun i=>C*(a i+‖a i • X (p i)‖)+C*(a i+‖a i • X (b i)‖)) α (𝓝 (C*‖x‖+C*‖x‖)):=by
    simpa only [X,Function.comp_apply,zero_add] using ((small.add pc.norm).const_mul C).add ((small.add bc.norm).const_mul C)
  have bad:=le_of_tendsto_of_tendsto' obs right (fun i=>calc
    a i*F (p i)-a i*F (b i)≤|a i*F (p i)|+|a i*F (b i)|:=by linarith [le_abs_self (a i*F (p i)),neg_abs_le (a i*F (b i))]
    _≤_:=add_le_add (bound i (p i)) (bound i (b i)))
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_nonflat_leaf_of_an_arbitrary_unmarked_original_blowdown_forces_superlinear_ambient_growth_for_every_cutoff_of_its_original_scalar_conormal_height
