import TwoAxisHelicoid.PaperAllOriginalVectorConjugateBlowdownsHaveTheExactOrientedPhysicalQuarterTurnProfile
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter Metric Topology Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal

/-- At all sufficiently large physical radii the signed vector remainder
has norm at most the absolute axial height, up to an arbitrarily small
fraction of the physical radius. -/
theorem the_true_signed_vector_quarter_turn_remainder_is_uniformly_bounded_by_the_absolute_axial_height
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃U:ChartedSpace ℂ (OnePoint M),letI:=U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)
    (common:∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)

    (rc:Continuous (coordinateToEuclidean ∘ R))(unitR:∀p,‖coordinateToEuclidean (R p)‖=1)
    (orthR:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0):
    let X:=coordinateToEuclidean ∘ s.position
    let F:=fun p=>coordinateToEuclidean (Y p)+originalPoleOrientationSign m (coordinateToEuclidean (R p)) • originalPhysicalPlaneQuarterTurn m (X p)
    ∀ε>0,∃r>0,∀p:s.carrier,r≤‖X p‖ → ‖‖X p‖⁻¹ • F p‖ < |inner ℝ (‖X p‖⁻¹ • X p) m| + ε:=by
  intro X F ε ep
  by_contra missing
  have bad(i:ℕ):∃p:s.carrier,(i:ℝ)+1≤‖X p‖ ∧ |inner ℝ (‖X p‖⁻¹ • X p) m| + ε≤‖‖X p‖⁻¹ • F p‖:=by
    by_contra! good
    exact missing ⟨(i:ℝ)+1,by positivity,good⟩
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
  obtain ⟨x,hx,k,inc,cx⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (show ∀i,f i∈sphere (0:E3) 1 from fun i=>mem_sphere_zero_iff_norm.mpr (nm i))
  obtain ⟨j,P,L,l,mono,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s (a ∘ k) (fun i=>ap _) (sh.comp inc.tendsto_atTop)
  let u:=fun n=>p (k (j n))
  have pos:Tendsto (fun n=>(a ∘ k ∘ j) n • X (u n)) (l:Filter ℕ) (𝓝 x):=
    (cx.comp mono.tendsto_atTop).mono_left finer
  have nz:x≠0:=by intro xx;rw [xx,mem_sphere_zero_iff_norm,norm_zero] at hx;norm_num at hx
  obtain ⟨G,g0,lip,_,cv⟩:=every_original_material_sheet_of_the_nonfillable_surface_has_the_exact_signed_vector_conjugate_profile
    s hs normal hT no horizontal vertical axis common ck Y R law rc unitR orthR ((a ∘ k) ∘ j) ((sh.comp inc.tendsto_atTop).comp mono.tendsto_atTop) finer A org blow reg hits outside
  have cg:=cv x nz u pos
  have actual:Tendsto (fun n=>(a ∘ k ∘ j) n • F (u n)) (l:Filter ℕ) (𝓝 (G (inner ℝ x m))):=by
    apply cg.congr
    intro n
    dsimp only [F,X,Function.comp_def]
    rw [smul_add,map_smul,smul_comm]
  have hl:|inner ℝ x m| + ε≤‖G (inner ℝ x m)‖:=le_of_tendsto_of_tendsto' ((pos.inner (tendsto_const_nhds (x:=m))).abs.add_const ε) actual.norm (fun n=>big _)
  have upper:=lip.dist_le_mul (inner ℝ x m) 0
  rw [g0,dist_zero_right,Real.dist_eq,sub_zero,NNReal.coe_one,one_mul] at upper
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_signed_vector_quarter_turn_remainder_is_uniformly_bounded_by_the_absolute_axial_height
