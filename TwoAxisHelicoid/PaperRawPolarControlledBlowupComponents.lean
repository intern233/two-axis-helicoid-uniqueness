import TwoAxisHelicoid.PaperRawPolarMarksCurvatureDoubling
import TwoAxisHelicoid.PaperPositiveFluxBlowupComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
/-- The high-curvature alternative at the raw isolated polar flux marks
produces distinct, reachable, curvature-controlled blowup centers.
Their conjugate height, the full extrinsic component, and the arbitrarily
many controlled intrinsic curvature lengths belong to the very same disk. -/
theorem raw_isolated_polar_flux_marks_have_distinct_controlled_blowup_components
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
    let K:=surfaceCurvatureScale (physicalDiskCartesian Z)
    ∃(κ c:ℝ)(p:ℕ→cm1OpenDisk 1),0<κ ∧ κ<1 ∧ 0<c ∧ 80*c<1/32 ∧
      (∀i,0<‖Z (p i)‖ ∧ κ*‖Z (p i)‖ < inner ℝ (Z (p i)) m) ∧
      Tendsto (fun i=>Z (p i)) atTop (𝓝 0) ∧ Tendsto (fun i=>|φ (Z (p i))|) atTop atTop ∧
      ∀H:ℕ→ℝ,(∀i,1≤H i) → (∀i,0<K (p i)) →
        Tendsto (fun i=>(H i/K (p i))/‖Z (p i)‖) atTop (𝓝 0) →
        ∀ᶠ i in atTop,∃q:cm1OpenDisk 1,q≠p i ∧ K (p i)≤K q ∧
          HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) (p i) q (2*H i/K (p i)) ∧
          |φ (Z q)-φ (Z (p i))|≤8*H i/K (p i) ∧
          (∀z:cm1OpenDisk 1,HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) q z (H i/K q) → K z≤2*K q) ∧
          ∀z∈connectedComponentIn ((fun t:cm1OpenDisk 1=>Z t) ⁻¹' ball (Z q) (c/K q)) q,
            HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) q z (80*dist (Z z) (Z q)) ∧ K z≤2*K q:=by
  intro K
  obtain ⟨κ,p,kp,k1,cone,shr,flux,double⟩:=raw_isolated_polar_marks_exclude_centered_curvature_blowup_pairs
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat Z F φ b emb ran geo an rep ct
  obtain ⟨c,cp,cs,chooseCenter⟩:=positive_disk_flux_controlled_blowup_component
  obtain ⟨_,_,_,_,_,_,_,closedSide,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  have cl:∀z∈closure (range (fun q:cm1OpenDisk 1=>Z q)),0 < inner ℝ z m → z∈range (fun q:cm1OpenDisk 1=>Z q):=by
    change ∀z∈closure (range (fun q:complexUnitDisk=>Z q)),0 < inner ℝ z m → z∈range (fun q:complexUnitDisk=>Z q)
    rw [ran];exact closedSide
  refine ⟨κ,c,p,kp,k1,cp,cs,cone,shr,flux,?_⟩
  intro H one curved small
  let d(i:ℕ):ℝ:=(K (p i))⁻¹
  have pos(i:ℕ):0<d i:=inv_pos.mpr (curved i)
  have bound(i:ℕ):d i≤H i/K (p i):=by
    change (K (p i))⁻¹≤_
    rw [←one_div]
    exact div_le_div_of_nonneg_right (one i) (curved i).le
  have ds:Tendsto (fun i=>d i/‖Z (p i)‖) atTop (𝓝 0):=squeeze_zero
    (fun i=>div_nonneg (pos i).le (norm_nonneg _))
    (fun i=>div_le_div_of_nonneg_right (bound i) (norm_nonneg _)) small
  have bd:=double d pos ds 1 zero_lt_one
  filter_upwards [bd,small.eventually (gt_mem_nhds (div_pos kp (by norm_num : (0:ℝ)<4)))] with i higher smalli
  have room:4*H i/K (p i) < inner ℝ (Z (p i)) m:=by
    have h: H i/K (p i)<κ/4*‖Z (p i)‖:=(div_lt_iff₀ (cone i).1).mp smalli
    linarith [(cone i).2,show 4*H i/K (p i)=4*(H i/K (p i)) by ring]
  obtain ⟨q,grow,near,fluxbd,control,chords⟩:=chooseCenter Z F φ m b flat.1 emb geo an rep cl (p i) (H i) (one i) (curved i) room
  refine ⟨q,?_,grow,near,fluxbd,control,chords⟩
  rintro rfl
  have onecur:1≤d i*surfaceCurvatureScale (physicalDiskCartesian Z) (p i):=by
    change 1≤(K (p i))⁻¹*K (p i)
    rw [inv_mul_cancel₀ (curved i).ne']
  obtain ⟨z,path,larger⟩:=higher onecur
  have leq:d i*(1/32)≤H i/K (p i):=(by nlinarith [pos i]:d i*(1/32)≤d i).trans (bound i)
  have lower:K z≤2*K (p i):=control z (path.mono leq)
  change 2<(K (p i))⁻¹*K z at larger
  rw [←div_eq_inv_mul,lt_div_iff₀ (curved i)] at larger
  exact (not_lt_of_ge lower) larger
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_polar_flux_marks_have_distinct_controlled_blowup_components
