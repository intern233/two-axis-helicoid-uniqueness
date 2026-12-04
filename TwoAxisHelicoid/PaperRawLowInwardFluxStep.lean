import TwoAxisHelicoid.PaperInwardLogDiskPhysicalPath
import TwoAxisHelicoid.PaperPhysicalDiskTangentSpeed
import TwoAxisHelicoid.PaperRawSharpNormalHeightTilt
import TwoAxisHelicoid.PaperPhysicalLipschitzPathFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal

/-- Every low physical point has an actual inward step on the same
leaf whose radius shrinks by exp(-1/2), whose height stays between
3/4 and 5/4 of its original value, with uniformly bounded true flux. -/
theorem raw_original_axis_inward_logarithmic_flux_step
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
    (P:E3→L[ℝ]ℂ)(np:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v m|)
    (ker:∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)):
    ∃θ:ℝ,0<θ ∧ ∀y∈A.leaf m,inner ℝ y m<θ*‖P y‖→∃z∈A.leaf m,
      ‖P z‖=Real.exp (-1/2)*‖P y‖ ∧ (3/4:ℝ)*inner ℝ y m ≤ inner ℝ z m ∧
      inner ℝ z m≤(5/4:ℝ)*inner ℝ y m ∧ |φ y-φ z|≤4*‖P y‖:=by
  obtain ⟨reg,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  obtain ⟨η,ηp,local₀⟩:=raw_normal_original_axis_low_log_graph_small_height_variation
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad P np split ker (ε:=1/4) (by norm_num)
  obtain ⟨ξ,ξp,tilt⟩:=raw_normal_original_axis_log_height_slope_tends_to_zero
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad (ε:=1) zero_lt_one
  let δ:=min ξ (1/2:ℝ)
  have pd:0<δ:=lt_min ξp (by norm_num)
  let θ:=min η (δ*Real.exp (-1)/2)
  have tp:0<θ:=lt_min ηp (by positivity)
  refine ⟨θ,tp,?_⟩
  intro y hy low
  obtain ⟨G,center,data⟩:=local₀ y hy (low.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
  let z₁:closedBall (0:ℂ) 1:=⟨((-1/2:ℝ):ℂ),by rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs];norm_num⟩
  have hypo(z:closedBall (0:ℂ) 1):inner ℝ (G z) m<δ*‖G z‖:=by
    have h₁:inner ℝ (G z) m<2*inner ℝ y m:=by linarith [(abs_lt.mp (data z).2.2).2,(side y hy).1]
    have re: -1≤(z:ℂ).re:=by linarith [(abs_le.mp (Complex.abs_re_le_norm (z:ℂ))).1,mem_closedBall_zero_iff.mp z.property]
    have grow:=Real.exp_le_exp.mpr re
    have sep:‖P (G z)‖=Real.exp (z:ℂ).re*‖P y‖:=by rw [(data z).2.1,norm_mul,Complex.norm_exp]
    have radius:Real.exp (-1)*‖P y‖≤‖G z‖:=(by rw [sep];exact mul_le_mul_of_nonneg_right grow (norm_nonneg _) : Real.exp (-1)*‖P y‖≤‖P (G z)‖).trans (np _)
    have l₀:=low.trans_le (mul_le_mul_of_nonneg_right (min_le_right η (δ*Real.exp (-1)/2)) (norm_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left radius pd.le]
  have bound(z:closedBall (0:ℂ) 1)(w:ℂ)(hw:w∈complexUnitDisk)(eq:Z w=G z)(v:ℂ):
      ‖fderiv ℝ Z w v‖≤2*‖P (fderiv ℝ Z w v)‖:=by
    apply harmonic_leaf_disk_projected_speed finer A regular reg Z m P split (fun w hw=>ran ▸ mem_range_self (⟨w,hw⟩:complexUnitDisk)) (fun w hw=>(geo w hw).1) hw _ v
    intro u hu
    have hb:=hypo z
    have sl:=tilt (G z) (data z).1 (hb.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))) u (eq ▸ hu)
    have small:=hb.trans_le (mul_le_mul_of_nonneg_right (min_le_right ξ (1/2:ℝ)) (norm_nonneg _))
    have nz:G z≠0:=by intro e;have h:=(side _ (data z).1).1;rw [e,inner_zero_left] at h;exact lt_irrefl _ h
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr nz)
    rw [one_mul] at sl
    nlinarith [mul_le_mul_of_nonneg_right small.le (norm_nonneg (coordinateToEuclidean u))]
  obtain ⟨γ,lg,a,v,within⟩:=inward_log_disk_has_uniform_physical_path Z G P (P y) emb (fun w hw=>⟨(geo w hw).1,(geo w hw).2.2⟩)
    (fun z=>ran ▸ (data z).1) (fun z=>(data z).2.1) bound
  have inc:=embedded_disk_flux_along_lipschitz_physical_path Z F φ m b flat.1 emb geo an rep γ lg (by
    intro t;obtain ⟨z,e⟩:=within t;exact e ▸ (ran ▸ (data z).1))
  have ht:=abs_lt.mp (data z₁).2.2
  have pe:‖P (G z₁)‖=Real.exp (-1/2)*‖P y‖:=by rw [(data z₁).2.1,norm_mul,Complex.norm_exp];rfl
  refine ⟨G z₁,(data z₁).1,pe,by linarith,by linarith,?_⟩
  have y0:γ 0=y:=a.trans center
  change γ 1=G z₁ at v
  rw [v,y0,abs_sub_comm,coe_nnnorm] at inc
  exact inc
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_inward_logarithmic_flux_step
