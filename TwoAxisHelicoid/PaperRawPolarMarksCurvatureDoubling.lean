import TwoAxisHelicoid.PaperIntrinsicMarkedCurvatureEstimate
import TwoAxisHelicoid.PaperRawPolarHighFluxTangentMarks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- On the actual isolated positive leaf one can select high-flux marks
so that a curvature-sized concentration at any smaller scale forces a
genuinely higher-curvature point reached on the same physical leaf
by a curve of Lipschitz speed at most one thirty-second of that scale.
No disk parameter, normal bubble, or local curvature estimate is assumed. -/
theorem raw_isolated_polar_marks_exclude_centered_curvature_blowup_pairs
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

    (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(b:ℝ)(emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (ran:range (fun w:complexUnitDisk=>Z (w:ℂ))=A.leaf m)
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
      (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b)

    (ct:ContinuousOn φ (A.leaf m)):
    ∃(κ:ℝ)(p:ℕ→cm1OpenDisk 1),0<κ ∧ κ<1 ∧ (∀i,0<‖Z (p i)‖ ∧ κ*‖Z (p i)‖ < inner ℝ (Z (p i)) m) ∧
      Tendsto (fun i=>Z (p i)) atTop (𝓝 0) ∧ Tendsto (fun i=>|φ (Z (p i))|) atTop atTop ∧
      ∀d:ℕ→ℝ,(∀i,0<d i) → Tendsto (fun i=>d i/‖Z (p i)‖) atTop (𝓝 0) →
        ∀ε:ℝ,0<ε → ∀ᶠ i in atTop, ε≤d i*surfaceCurvatureScale (physicalDiskCartesian Z) (p i) →
          ∃q:cm1OpenDisk 1,HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) (p i) q (d i*(1/32)) ∧ 2<d i*surfaceCurvatureScale (physicalDiskCartesian Z) q:=by
  obtain ⟨η,ep,unb⟩:=raw_isolated_axis_polar_marks_with_conical_contact s horizontal vertical finer shrinks A iso blowup regular hits outside
    N nc unit orth m axis flat Z F φ b emb ran geo an rep ct
  obtain ⟨_,_,_,_,_,_,_,closedSide,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  have cl:∀z∈closure (range (fun q:cm1OpenDisk 1=>Z q)),0 < inner ℝ z m → z∈range (fun q:cm1OpenDisk 1=>Z q):=by
    change ∀z∈closure (range (fun q:complexUnitDisk=>Z q)),0 < inner ℝ z m → z∈range (fun q:complexUnitDisk=>Z q)
    rw [ran];exact closedSide
  let κ:=min (η/2) (1/2:ℝ)
  have kp:0<κ:=lt_min (half_pos ep) (by norm_num)
  have ke:κ<η:=(min_le_left _ _).trans_lt (half_lt_self ep)
  have k1:κ<1:=(min_le_right _ _).trans_lt (by norm_num)
  let slope(i:ℕ):ℝ:=(i:ℝ)+1
  let e(i:ℕ):ℝ:=1/slope i
  have pos(i:ℕ):0<slope i:=by dsimp [slope];positivity
  have e1(i:ℕ):e i≤1:=by dsimp [e,slope];rw [div_le_iff₀ (by positivity)];simp
  choose y leaf yp small high flux best _ using fun i:ℕ=>unb κ kp ke (e i) (one_div_pos.mpr (pos i)) (e1 i) (i:ℝ) (slope i) (pos i)
  choose p identity using fun i=>show ∃p:cm1OpenDisk 1,Z p=y i from (show y i∈range (fun q:complexUnitDisk=>Z q) from ran ▸ leaf i)
  have upper(i:ℕ):κ*‖Z (p i)‖ < inner ℝ (Z (p i)) m:=by
    have h:=high i;rw [identity];change 0 < inner ℝ (y i) m-κ*‖y i‖ at h;linarith
  have yn:Tendsto (fun i=>‖Z (p i)‖) atTop (𝓝 0):=squeeze_zero (fun _=>norm_nonneg _) (fun i=>by rw [identity];exact (small i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have grow:Tendsto (fun i=>|φ (Z (p i))|) atTop atTop:=tendsto_atTop_mono (fun i=>by rw [identity];exact (flux i).le) tendsto_natCast_atTop_atTop
  refine ⟨κ,p,kp,k1,fun i=>⟨identity i ▸ yp _,upper _⟩,tendsto_zero_iff_norm_tendsto_zero.mpr yn,grow,?_⟩
  intro d dp ds ε ep
  let r:ℝ:=1/4096
  let E(i:ℕ):ℝ:=768*((80*r/slope i+200*κ*r^2*(d i/‖Z (p i)‖))/(1-κ))/r^2
  have dz:Tendsto d atTop (𝓝 0):=by
    have h:=ds.mul yn
    simpa only [identity,div_mul_cancel₀ _ (yp _).ne',mul_zero] using h
  have space:∀ᶠ i in atTop,‖Z (p i)‖+20*d i*r≤1:=by
    have l:Tendsto (fun i=>‖Z (p i)‖+20*d i*r) atTop (𝓝 0):=by
      simpa only [mul_zero,zero_mul,add_zero] using yn.add ((tendsto_const_nhds (x:=(20:ℝ))).mul dz |>.mul_const r)
    exact (l.eventually (gt_mem_nhds zero_lt_one)).mono fun i h=>h.le
  have cut:∀ᶠ i in atTop,d i < inner ℝ (Z (p i)) m:=by
    filter_upwards [ds.eventually (gt_mem_nhds kp)] with i h
    exact ((div_lt_iff₀ (identity i ▸ yp _)).mp h).trans (upper i)
  have inv:Tendsto (fun i=>(slope i)⁻¹) atTop (𝓝 0):=by
    have e₀:Tendsto (fun i:ℕ=>(1:ℝ)/((i:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [one_div,slope] using e₀
  have limit:Tendsto E atTop (𝓝 0):=by
    have l:=(tendsto_const_nhds (x:=80*r)).mul inv
    have q:=(tendsto_const_nhds (x:=200*κ*r^2)).mul ds
    simpa only [E,div_eq_mul_inv,mul_zero,zero_mul,add_zero] using (((l.add q).div_const (1-κ)).const_mul 768).div_const (r^2)
  filter_upwards [space,cut,limit.eventually (gt_mem_nhds ep)] with i room hi less
  intro lb
  by_contra! none
  have support(γ:unitInterval→E3)(K:ℝ≥0)(lip:LipschitzWith K γ)(st:γ 0=Z (p i))(en:‖γ 1‖≤1)
      (im:∀t,γ t∈range (fun q:cm1OpenDisk 1=>Z q)):
      inner ℝ (γ 1-Z (p i)) (m-(κ/‖Z (p i)‖) • Z (p i)) ≤
        4*(K:ℝ)/slope i+κ*‖γ 1-Z (p i)‖^2/(2*‖Z (p i)‖):=by
    rw [identity] at st ⊢
    exact conical_contact_path_quadratic_support Z F φ m b flat.1 emb geo an rep (yp i) kp.le (pos i)
      (fun z hz=>best i z (ran ▸ hz)) γ lip st en im
  have cap:=positive_leaf_marked_curvature_estimate Z geo emb m flat.1 cl (p i) (identity i ▸ yp _) kp.le k1 (pos i) support (dp i) hi room none
  exact (not_lt_of_ge lb) (cap.trans_lt less)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_polar_marks_exclude_centered_curvature_blowup_pairs
