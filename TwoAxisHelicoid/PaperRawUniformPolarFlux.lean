import TwoAxisHelicoid.PaperRawUniformPolarCapPaths
import TwoAxisHelicoid.PaperPhysicalLipschitzPathFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal

/-- For every actual globally normalized analytic height conjugate,
its flux on a fixed positive polar cap is bounded linearly by the
physical radius at all scales. -/
theorem raw_original_axis_polar_flux_linear_bound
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
    (base:∀t:ℝ,0<t→φ (t • m)=0){η:ℝ}(ep:0<η):
    ∃C:ℝ,0<C ∧ ∀y∈L,y≠0→η*‖y‖ ≤ inner ℝ y m→|φ y|≤C*‖y‖:=by
  obtain ⟨K,paths⟩:=raw_original_axis_uniform_physical_polar_cap_paths s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad ep
  refine ⟨4*(K:ℝ)+1,by positivity,?_⟩
  intro y hL ny direction
  let R:=‖y‖
  have rp:0<R:=norm_pos_iff.mpr ny
  let w:=R⁻¹ • y
  have norm:‖w‖=1:=by rw [show w=R⁻¹ • y from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)];exact inv_mul_cancel₀ rp.ne'
  have same:R • w=y:=smul_inv_smul₀ rp.ne' _
  have upper:η ≤ inner ℝ w m:=by
    change η ≤ inner ℝ (R⁻¹ • y) m
    rw [real_inner_smul_left,←div_eq_inv_mul]
    exact (le_div_iff₀ rp).mpr direction
  obtain ⟨γ,lip,a,v,inside⟩:=paths R w rp norm upper (same ▸ hL)
  let Y(t:unitInterval):=R • γ t
  have yl:LipschitzWith (‖R‖₊*K) Y:=LipschitzWith.of_dist_le_mul (fun t u=>by
    change dist (R • γ t) (R • γ u)≤_
    rw [dist_smul₀]
    exact (mul_le_mul_of_nonneg_left (lip.dist_le_mul t u) (norm_nonneg R)).trans_eq (by simp only [NNReal.coe_mul,coe_nnnorm];ring))
  have h:=embedded_disk_flux_along_lipschitz_physical_path Z F φ m b flat.1 emb geo an rep Y yl (fun t=>ran ▸ inside t)
  have y0:Y 0=y:=by change R • γ 0=y;rw [a,same]
  have y1:Y 1=R • m:=by change R • γ 1=R • m;rw [v]
  rw [y0,y1,base R rp,zero_sub,abs_neg,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos rp] at h
  change |φ y|≤(4*(K:ℝ)+1)*R
  nlinarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_polar_flux_linear_bound
