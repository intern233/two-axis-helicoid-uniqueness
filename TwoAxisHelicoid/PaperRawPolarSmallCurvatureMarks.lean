import TwoAxisHelicoid.PaperRawPolarHighFluxTangentMarks
import TwoAxisHelicoid.PaperSmoothFluxConeMaximizers
import TwoAxisHelicoid.PaperSmoothConicalFluxContactCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
/-- In any prescribed small-curvature regime the raw isolated positive
leaf has arbitrarily high conjugate flux at true polar marks, with
both the radius times principal curvature and the tilt from the
horizontal plane bounded by the prescribed number at the same point. -/
theorem raw_polar_marks_with_arbitrarily_small_scaled_curvature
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
    ∀δ:ℝ,0<δ → ∃κ:ℝ,0<κ ∧ κ<1 ∧ ∀r:ℝ,0<r → ∀M:ℝ,
      ∃p:cm1OpenDisk 1,0<‖Z p‖ ∧ ‖Z p‖<r ∧ κ*‖Z p‖ < inner ℝ (Z p) m ∧ M < |φ (Z p)| ∧
        ‖Z p‖*surfaceCurvatureScale (physicalDiskCartesian Z) p≤δ ∧
        ∀v:ℂ,|inner ℝ (fderiv ℝ Z p v) m|≤δ*‖fderiv ℝ Z p v‖:=by
  obtain ⟨η,ηp,cap⟩:=raw_isolated_axis_conjugate_blowup_in_positive_cone
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat Z F φ b emb ran geo an rep ct
  obtain ⟨_,_,side,_,_,_,_,closedSide,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  intro δ δp
  let κ:=min (min (η/2) (δ/16)) (1/8:ℝ)
  have kp:0<κ:=lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have ke:κ<η:=((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ηp)
  have kd:κ≤δ/16:=(min_le_left _ _).trans (min_le_right _ _)
  have ks:κ≤1/8:=min_le_right _ _
  refine ⟨κ,kp,ks.trans_lt (by norm_num),?_⟩
  intro r rp M
  let ε:=min (1/16:ℝ) (δ/256)
  have ep:0<ε:=lt_min (by norm_num) (by positivity)
  obtain ⟨a,y,ap,ae,yw,yp,yr,_,gy,big,_,best⟩:=smooth_conical_maximizers_of_unbounded_polar_flux m φ flat.1
    (fun y hy=>(side y hy).1) closedSide ct cap kp ke (lt_min rp (by norm_num : (0:ℝ)<1)) ep M
  have inrange:y∈range (fun q:complexUnitDisk=>Z q):=ran ▸ yw
  obtain ⟨p,rfl⟩:=inrange
  have a₁:a≤1/16:=ae.le.trans (min_le_left _ _)
  have ad:a≤δ/256:=ae.le.trans (min_le_right _ _)
  have small:‖Z p‖<1:=yr.trans_le (min_le_right _ _)
  have test:∀z∈range (fun q:cm1OpenDisk 1=>Z q),‖z‖≤1→inner ℝ z m-κ*‖z‖+1-Real.cos (a*φ z)≤
        inner ℝ (Z p) m-κ*‖Z p‖+1-Real.cos (a*φ (Z p)):=fun z h=>best z (ran ▸ h)
  obtain ⟨cur,tilt⟩:=smooth_conical_flux_contact_physical_curvature Z F φ m b flat.1 geo an rep p kp.le (by linarith) ap.le (by linarith) yp small test
  refine ⟨p,yp,yr.trans_le (min_le_left _ _),sub_pos.mp gy,big,?_,?_⟩
  · have scaled:=mul_le_mul_of_nonneg_left cur yp.le
    have budget:‖Z p‖*(4*κ/‖Z p‖+128*a^2)=4*κ+128*a^2*‖Z p‖:=by field_simp [yp.ne']
    rw [budget] at scaled
    have a2:=mul_le_mul_of_nonneg_left a₁ ap.le
    have err:=mul_le_mul_of_nonneg_left small.le (sq_nonneg a)
    exact scaled.trans (by nlinarith only [a2,err,kd,ad,δp])
  · intro v
    let u:=fderiv ℝ Z p v
    have e:inner ℝ u m=inner ℝ u (m-(κ/‖Z p‖) • Z p)+(κ/‖Z p‖)*inner ℝ u (Z p):=by
      rw [inner_sub_right,real_inner_smul_right];ring
    change |inner ℝ u m|≤δ*‖u‖
    rw [e]
    apply (abs_add_le _ _).trans
    have bound:=abs_real_inner_le_norm u (Z p)
    rw [abs_mul,abs_of_nonneg (div_nonneg kp.le yp.le)]
    have second:=mul_le_mul_of_nonneg_left bound (div_nonneg kp.le yp.le)
    have simpBound:κ/‖Z p‖*(‖u‖*‖Z p‖)=κ*‖u‖:=by field_simp [yp.ne']
    rw [simpBound] at second
    have budget:a+κ≤δ:=by linarith
    calc
      _ ≤ a*‖u‖+κ*‖u‖:=add_le_add (tilt v) second
      _ ≤ δ*‖u‖:=by rw [←add_mul];exact mul_le_mul_of_nonneg_right budget (norm_nonneg _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_polar_marks_with_arbitrarily_small_scaled_curvature
