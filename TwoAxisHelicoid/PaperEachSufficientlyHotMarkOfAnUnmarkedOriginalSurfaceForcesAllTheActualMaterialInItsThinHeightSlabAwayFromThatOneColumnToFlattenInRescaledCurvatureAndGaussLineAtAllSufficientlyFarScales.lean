import TwoAxisHelicoid.PaperInEveryActualUnmarkedOriginalBlowdownAllMaterialApproachingTheHeightOfAnyGenuineSingularityAtADifferentSpatialPointHasVanishingRescaledCurvatureAndACommonGaussLine

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

private theorem hot_material_limit_mem {s:PaperSurface} {a:ℕ→ℝ} (D:RawEndLimit s a) (q:ℕ→s.carrier)
    {x:E3} (xc:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (D.l:Filter ℕ) (𝓝 x))
    (unbounded:Tendsto (fun i=>surfaceCurvatureScale s.position (q i)/a i) (D.l:Filter ℕ) atTop):x∈D.P := by
  by_contra miss
  obtain ⟨V,nv,B,cap⟩:=D.regular x miss
  have inV:∀ᶠ i in (D.l:Filter ℕ),a i • coordinateToEuclidean (s.position (q i))∈V := xc nv
  obtain ⟨i,vi,large,bd⟩:=(inV.and ((unbounded.eventually_gt_atTop B).and (D.finer cap))).exists
  have upper:=bd (q i) vi
  have scale:=positive_surface_dilation_curvature s.regular_charts s.minimal (D.atlas.positive i) 0 (q i)
  rw [show surfaceCurvatureScale (fun q=>a i • s.position q) (q i)=surfaceCurvatureScale s.position (q i)/a i by simpa only [sub_zero] using scale] at upper
  exact large.not_ge upper

/-- One actual sufficiently hot mark determines a whole nearly flat slab
outside its prescribed physical neighborhood. All sheets in the slab satisfy
the simultaneous curvature and Gauss-line bounds; its center can depend on
the observation scale. -/
theorem each_sufficiently_hot_original_mark_forces_all_material_in_its_thin_height_slab_away_from_that_single_spatial_mark_to_be_arbitrarily_flat_in_curvature_and_gauss_line
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3} (choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    (R:ℝ) {ρ ε:ℝ} (sepPos:0<ρ) (ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∃B>0,∀a∈Ioo (0:ℝ) δ,∀p q:s.carrier,‖a • X p‖≤R → ‖a • X q‖≤R →
      B*a<surfaceCurvatureScale s.position q → ρ≤dist (a • X p) (a • X q) →
      |inner ℝ (a • X p-a • X q) (u a)| < δ →
      surfaceCurvatureScale s.position p<ε*a ∧ (‖N (X p)-u a‖<ε ∨ ‖N (X p)+u a‖<ε) := by
  intro X
  let good:=fun a (p:s.carrier)=>surfaceCurvatureScale s.position p<ε*a ∧ (‖N (X p)-u a‖<ε ∨ ‖N (X p)+u a‖<ε)
  change ∃δ>0,∃B>0,∀a∈Ioo (0:ℝ) δ,∀p q:s.carrier,‖a • X p‖≤R → ‖a • X q‖≤R → B*a<surfaceCurvatureScale s.position q → ρ≤dist (a • X p) (a • X q) → |inner ℝ (a • X p-a • X q) (u a)| < δ → good a p
  by_contra! bad
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  let k(i:ℕ):ℝ:=(i:ℝ)+1
  have ep'(i:ℕ):0<e i := by dsimp [e];positivity
  have kp(i:ℕ):0<k i := by dsimp [k];positivity
  choose a ab p q pR qR qHot far thin fail using fun i:ℕ=>bad (e i) (ep' i) (k i) (kp i)
  have ap(i:ℕ):0<a i := (ab i).1
  have ez:Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have sh:Tendsto a atTop (𝓝 0) := squeeze_zero (fun i=>(ap i).le) (fun i=>(ab i).2.le) ez
  obtain ⟨f,inc,⟨D⟩⟩:=exists_raw_end_limit_on_subsequence s a ap sh
  let v:=fun i=>u (a (f i))
  let P:=fun i=>a (f i) • X (p (f i))
  let Q:=fun i=>a (f i) • X (q (f i))
  have cv : ∀ᶠ i in (D.l:Filter ℕ),v i∈sphere (0:E3) 1 := .of_forall (fun i=>by change dist (u (a (f i))) 0=1;rw [dist_zero_right,choice.1])
  have cp : ∀ᶠ i in (D.l:Filter ℕ),P i∈closedBall (0:E3) R := .of_forall (fun i=>mem_closedBall_zero_iff.mpr (pR (f i)))
  have cq : ∀ᶠ i in (D.l:Filter ℕ),Q i∈closedBall (0:E3) R := .of_forall (fun i=>mem_closedBall_zero_iff.mpr (qR (f i)))
  obtain ⟨m,_,mlim⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (D.l.map v) cv
  obtain ⟨x,_,xlim⟩:=(isCompact_closedBall (0:E3) R).ultrafilter_le_nhds' (D.l.map P) cp
  obtain ⟨y,_,ylim⟩:=(isCompact_closedBall (0:E3) R).ultrafilter_le_nhds' (D.l.map Q) cq
  have mc:Tendsto v (D.l:Filter ℕ) (𝓝 m) := mlim
  have xc:Tendsto P (D.l:Filter ℕ) (𝓝 x) := xlim
  have yc:Tendsto Q (D.l:Filter ℕ) (𝓝 y) := ylim
  have kb:Tendsto k atTop atTop := by
    apply tendsto_atTop_mono (f:=fun i:ℕ=>(i:ℝ)) (fun i=>by dsimp [k];linarith)
    exact tendsto_natCast_atTop_atTop
  have kf:Tendsto (fun i=>k (f i)) (D.l:Filter ℕ) atTop := (kb.comp inc.tendsto_atTop).mono_left D.finer

  have ys:=hot_material_limit_mem D (q ∘ f) yc (tendsto_atTop_mono (fun i=> ((lt_div_iff₀ (ap (f i))).2 (qHot (f i))).le) kf)
  have apart : x≠y := dist_pos.mp (sepPos.trans_le (ge_of_tendsto (xc.dist yc) (.of_forall (fun i=>far (f i)))))
  have eb:Tendsto (fun i=>e (f i)) (D.l:Filter ℕ) (𝓝 0) := (ez.comp inc.tendsto_atTop).mono_left D.finer
  have limit : Tendsto (fun i=>|inner ℝ (P i-Q i) (v i)|) (D.l:Filter ℕ) (𝓝 0) :=
    squeeze_zero' (.of_forall (fun _=>abs_nonneg _)) (.of_forall (fun i=>(thin (f i)).le)) eb
  have zero:inner ℝ (x-y) m=0 := abs_eq_zero.mp (tendsto_nhds_unique ((xc.sub yc).inner (𝕜:=ℝ) mc).abs limit)
  rw [inner_sub_left,sub_eq_zero] at zero
  have works:=D.all_actual_material_approaching_a_different_spatial_point_at_the_height_of_a_true_singularity_flattens_in_curvature_and_in_its_moving_gauss_line normal choice mc (p ∘ f) xc ys apart zero ep
  obtain ⟨i,done⟩:=works.exists
  exact fail (f i) done

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_sufficiently_hot_original_mark_forces_all_material_in_its_thin_height_slab_away_from_that_single_spatial_mark_to_be_arbitrarily_flat_in_curvature_and_gauss_line
