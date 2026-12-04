import TwoAxisHelicoid.PaperNestedPhysicalCurvatureBubble
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- At the curvature lengths of high-curvature polar marks there are
genuinely smaller bubbles converging to the marked origin. Their own
curvature-normalized control radii diverge along the selected sequence. -/
theorem raw_isolated_polar_marks_have_nested_curvature_bubbles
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
      ((∀i,0<K (p i)) → Tendsto (fun i=>(K (p i))⁻¹/‖Z (p i)‖) atTop (𝓝 0) →
      ∃(j:ℕ→ℕ)(q:ℕ→cm1OpenDisk 1),StrictMono j ∧ ∀n:ℕ,
        let H:ℝ:=(n:ℝ)+1
        2*H^2*K (p (j n))<K (q n) ∧
        HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) (p (j n)) (q n) (2*(K (p (j n)))⁻¹/H) ∧
        |φ (Z (q n))-φ (Z (p (j n)))|≤8*(K (p (j n)))⁻¹/H ∧
        (∀w:cm1OpenDisk 1,HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) (q n) w (H/K (q n)) → K w≤2*K (q n)) ∧
        ∀w∈connectedComponentIn ((fun t:cm1OpenDisk 1=>Z t) ⁻¹' ball (Z (q n)) (c/K (q n))) (q n),
          HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) (q n) w (80*dist (Z w) (Z (q n))) ∧ K w≤2*K (q n)):=by
  intro K
  obtain ⟨κ,p,kp,k1,cone,shr,flux,dbl⟩:=raw_isolated_polar_marks_exclude_centered_curvature_blowup_pairs
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat Z F φ b emb ran geo an rep ct
  obtain ⟨c,cp,cs,nest⟩:=nested_physical_blowup_component_from_seed
  obtain ⟨_,_,_,_,_,_,_,closedSide,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  have cl:∀z∈closure (range (fun q:cm1OpenDisk 1=>Z q)),0 < inner ℝ z m → z∈range (fun q:cm1OpenDisk 1=>Z q):=by
    change ∀z∈closure (range (fun q:complexUnitDisk=>Z q)),0 < inner ℝ z m → z∈range (fun q:complexUnitDisk=>Z q)
    rw [ran];exact closedSide
  refine ⟨κ,c,p,kp,k1,cp,cs,cone,shr,flux,?_⟩
  intro pos fine
  let h(n:ℕ):ℝ:=(n:ℝ)+1
  let P(n i:ℕ)(q:cm1OpenDisk 1):Prop:=
    2*(h n)^2*K (p i)<K q ∧
    HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) (p i) q (2*(K (p i))⁻¹/h n) ∧
    |φ (Z q)-φ (Z (p i))|≤8*(K (p i))⁻¹/h n ∧
    (∀w:cm1OpenDisk 1,HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) q w (h n/K q) → K w≤2*K q) ∧
    ∀w∈connectedComponentIn ((fun t:cm1OpenDisk 1=>Z t) ⁻¹' ball (Z q) (c/K q)) q,
      HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) q w (80*dist (Z w) (Z q)) ∧ K w≤2*K q
  have ready(n:ℕ):∀ᶠ i in atTop,∃q:cm1OpenDisk 1,P n i q:=by
    have one:1≤h n:=by dsimp [h];linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hp:0<h n:=zero_lt_one.trans_le one
    have get:=curvature_seed_of_all_scale_doubling (fun t:cm1OpenDisk 1=>Z t) K p pos fine dbl hp
    filter_upwards [get,fine.eventually (gt_mem_nhds (div_pos kp (by norm_num:(0:ℝ)<3)))] with i seed less
    obtain ⟨z,high,edge⟩:=seed
    have room:3*(K (p i))⁻¹ < inner ℝ (Z (p i)) m:=by
      have small:(K (p i))⁻¹<κ/3*‖Z (p i)‖:=(div_lt_iff₀ (cone i).1).mp less
      linarith [(cone i).2]
    exact nest Z F φ m b flat.1 emb geo an rep cl (p i) z (h n) one (pos i) room high edge
  choose start usable using fun n=>eventually_atTop.mp (ready n)
  let j:ℕ→ℕ:=Nat.rec (start 0) (fun n prev=>max (prev+1) (start (n+1)))
  have mono:StrictMono j:=strictMono_nat_of_lt_succ fun n=>(Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have past(n:ℕ):start n≤j n:=by cases n with
    | zero=>exact le_rfl
    | succ n=>exact le_max_right _ _
  choose q qp using fun n=>usable n (j n) (past n)
  exact ⟨j,q,mono,qp⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_polar_marks_have_nested_curvature_bubbles
