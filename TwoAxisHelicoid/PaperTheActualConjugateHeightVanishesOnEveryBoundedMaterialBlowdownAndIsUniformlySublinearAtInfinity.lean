import TwoAxisHelicoid.PaperAPersistentTrueCentralAxisForcesTheFullRegularParallelPlaneFoliationAtEveryBlowdown
import TwoAxisHelicoid.PaperAllOriginalConjugateHeightBlowdownSamplesVanishFromLinearGrowth
import TwoAxisHelicoid.PaperOriginalAxialConjugateGrowsUniformlySublinearlyAtAllSpatialInfinity
import TwoAxisHelicoid.PaperTheOriginalSurfaceFlattensOutsideEveryAxisConeAndEveryGenuineCompanionIsSublinear
noncomputable section
namespace TwoAxisHelicoid.Paper.TrueCentralAxis
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace


/-- With the actual singular axis filling every height, every original
material sequence with a finite spatial limit has vanishing rescaled
untranslated axial conjugate on its own atlas filter. -/
theorem every_original_axial_companion_sample_has_zero_blowdown_value_from_linear_growth
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))

    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {B:ℝ}(growth:∀p:s.carrier,|inner ℝ m (coordinateToEuclidean (Y p))|≤B*(1+‖coordinateToEuclidean (s.position p)‖))
    {x:E3}(p:ℕ→s.carrier)(cv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) (l:Filter ℕ) (𝓝 x)):
    Tendsto (fun i=>inner ℝ m (a i • coordinateToEuclidean (Y (p i)))) (l:Filter ℕ) (𝓝 0):=by
  obtain ⟨full,_,_⟩:=linear_original_axial_companion_growth_forces_full_flat_raw_support s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS axis fp conf K Y R ck rc ru ro companion growth
  have unique(c:ℝ)(y:E3)(hy:y∈S)(yh:inner ℝ y m=c):y=c • m:=yh ▸ (conf y hy).1
  by_cases zero:inner ℝ x m=0
  · have org:=paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular
    apply linear_original_axial_companion_growth_annihilates_every_central_plane_sample s finer (shrinks.mono_left finer) A
      regular hits outside ck Y R ru ro companion fp org _ growth zero p cv
    intro y hy yh
    simpa only [zero_smul] using unique 0 y hy yh
  · let c:=inner ℝ x m
    have mark:c • m∈S:=full ▸ mem_range_self c
    have level:inner ℝ (c • m) m=c:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,fp.1];ring
    have flat:IsFlatBlowdownPlane A m c:=by simpa only [level] using (conf _ mark).2
    exact all_original_samples_of_an_entire_nonzero_axial_singular_plane_have_zero_limiting_companion_height s finer shrinks A
      regular hits outside ck Y R ru ro companion (hs.symm ▸ normal) horizontal vertical axis zero mark (blowup _ mark) flat (unique c) rfl p cv

/-- From a linear bound on an original axial companion one gets uniform
sublinear growth over *all* positions on the original end, with the
same material axis used to identify every raw singular set. -/
theorem original_linear_axial_conjugate_growth_improves_to_uniform_sublinear_growth
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)
    (all:∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0 ∧
        ∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {B:ℝ}(growth:∀p:s.carrier,|inner ℝ m (coordinateToEuclidean (Y p))|≤B*(1+‖coordinateToEuclidean (s.position p)‖)):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ε>0,∃r>0,∀p:s.carrier,r≤‖X p‖→|inner ℝ m (coordinateToEuclidean (Y p))|<ε*‖X p‖:=by
  intro X ε ep
  by_contra missing
  have bad(i:ℕ):∃p:s.carrier,(i:ℝ)+1≤‖X p‖ ∧ ε*‖X p‖≤|inner ℝ m (coordinateToEuclidean (Y p))|:=by
    by_contra! no
    exact missing ⟨(i:ℝ)+1,by positivity,no⟩
  choose p far big using bad
  let a(i:ℕ):=(‖X (p i)‖)⁻¹
  let f(i:ℕ):=a i • X (p i)
  have rp(i:ℕ):0<‖X (p i)‖:=lt_of_lt_of_le (by positivity:0<(i:ℝ)+1) (far i)
  have ap(i:ℕ):0<a i:=inv_pos.mpr (rp i)
  have sh:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun i=>(by linarith:(i:ℝ)≤(i:ℝ)+1).trans (far i)) tendsto_natCast_atTop_atTop)
  have nm(i:ℕ):‖f i‖=1:=by
    change ‖a i • X (p i)‖=1
    rw [norm_smul,Real.norm_of_nonneg (ap i).le];exact inv_mul_cancel₀ (rp i).ne'
  obtain ⟨x,_,k,inc,cx⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (show ∀i,f i∈sphere (0:E3) 1 from fun i=>mem_sphere_zero_iff_norm.mpr (nm i))
  obtain ⟨j,P,L,l,mono,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s (a ∘ k) (fun i=>ap _) (sh.comp inc.tendsto_atTop)
  have shrink:=(sh.comp inc.tendsto_atTop).comp mono.tendsto_atTop
  obtain ⟨fp,conf⟩:=all (a ∘ k ∘ j) shrink finer A org blow reg hits outside
  let q:=p ∘ k ∘ j
  have cv:Tendsto (fun i=>(a ∘ k ∘ j) i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 x):=
    (cx.comp mono.tendsto_atTop).mono_left finer
  have vz:=every_original_axial_companion_sample_has_zero_blowdown_value_from_linear_growth s horizontal vertical
    finer shrink A blow reg hits outside hs normal hS axis fp conf K Y R ck rc ru ro companion growth q cv
  have small:∀ᶠ i in (l:Filter ℕ),|inner ℝ m ((a ∘ k ∘ j) i • coordinateToEuclidean (Y (q i)))|<ε:=by
    simpa only [Real.dist_eq,sub_zero,Function.comp_apply] using Metric.tendsto_nhds.mp vz ε ep
  obtain ⟨i,low⟩:=small.exists
  simp only [Function.comp_apply,real_inner_smul_right,abs_mul,abs_of_pos (ap _)] at low
  have bad':ε≤a (k (j i))*|inner ℝ m (coordinateToEuclidean (Y (q i)))|:=by
    have b:ε≤|inner ℝ m (coordinateToEuclidean (Y (q i)))|/‖X (q i)‖:=(le_div_iff₀ (rp _)).mpr (big _)
    simpa only [a,q,Function.comp_apply,div_eq_inv_mul] using b
  exact (not_lt_of_ge bad') low

end TwoAxisHelicoid.Paper.TrueCentralAxis
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.every_original_axial_companion_sample_has_zero_blowdown_value_from_linear_growth
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.original_linear_axial_conjugate_growth_improves_to_uniform_sublinear_growth
