import TwoAxisHelicoid.PaperRawLowInwardFluxStep
import TwoAxisHelicoid.PaperInwardFluxComparison
import TwoAxisHelicoid.PaperRawUniformPolarFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal

/-- On the entire positive leaf the genuine height-flux potential
normalized along the axis grows at most linearly in the physical
radius. This includes all low sheets and all points of any bounded
physical cylinder. -/
theorem raw_original_axis_global_linear_conjugate_flux_bound
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0)
    {C R₀:ℝ}(cp:0<C)(quad:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(b:ℝ)(emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (ran:range (fun w:complexUnitDisk=>Z (w:ℂ))=A.leaf m)
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
      (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b)
    (base:∀t:ℝ,0<t→φ (t • m)=0):
    ∃D:ℝ,0<D ∧ ∀y∈A.leaf m,|φ y|≤D*‖y‖:=by
  obtain ⟨P,np,split,ker⟩:=complex_projection_normal_plane_estimates m flat.1
  obtain ⟨θ,tp,step⟩:=raw_original_axis_inward_logarithmic_flux_step s horizontal vertical finer shrinks A iso blowup regular hits outside
    N nc unit orth m axis flat cp quad Z F φ b emb ran geo an rep P np split ker
  obtain ⟨reg,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  let η:=θ/(θ+1)
  have ep:0<η:=div_pos tp (by positivity)
  obtain ⟨C₁,cp₁,upper⟩:=raw_original_axis_polar_flux_linear_bound s horizontal vertical finer shrinks A iso blowup regular hits outside
    N nc unit orth m axis flat cp quad Z F φ b emb ran geo an rep base ep
  let h(y:E3):=inner ℝ y m
  let p(y:E3):=‖P y‖
  have hp(y:E3)(hy:y∈A.leaf m):0<h y:=(side y hy).1
  have geom(y:E3)(hy:y∈A.leaf m):‖y‖≤p y+h y:=by simpa only [p,h,abs_of_pos (hp y hy)] using split y
  have high(y:E3)(hy:y∈A.leaf m)(room:θ*p y≤h y):|φ y|≤C₁*(p y+h y):=by
    have bound:η*‖y‖≤h y:=by
      rw [show η*‖y‖=(θ*‖y‖)/(θ+1) by dsimp [η];ring]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left (geom y hy) tp.le]
    have ny:y≠0:=by intro e;have z:=(side y hy).1;rw [e,inner_zero_left] at z;exact lt_irrefl _ z
    exact (upper y (A.leaf_subset_regular reg hy).1 ny bound).trans (mul_le_mul_of_nonneg_left (geom y hy) cp₁.le)
  have qsmall:Real.exp (-1/2)<(3/4:ℝ):=by
    rw [show (-1:ℝ)/2= -(1/2:ℝ) by ring,Real.exp_neg]
    apply (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr
    linarith [Real.add_one_le_exp (1/2:ℝ)]
  obtain ⟨T,tp',bound⟩:=inward_cone_flux_comparison (A.leaf m) h p φ tp (Real.exp_pos _) qsmall (by linarith) (by norm_num : 0≤(5/4:ℝ))
    cp₁.le hp (fun y _=>norm_nonneg (P y)) high step
  refine ⟨2*T,by positivity,?_⟩
  intro y hy
  have up:=abs_real_inner_le_norm y m
  rw [flat.1,mul_one,abs_of_pos (hp y hy)] at up
  have plus:p y+h y≤2*‖y‖:=by linarith [np y]
  exact (bound y hy).trans ((mul_le_mul_of_nonneg_left plus tp'.le).trans_eq (by ring))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_global_linear_conjugate_flux_bound
