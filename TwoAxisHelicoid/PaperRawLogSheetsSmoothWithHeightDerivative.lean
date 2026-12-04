import TwoAxisHelicoid.PaperRawSharpNormalHeightTilt
import TwoAxisHelicoid.PaperOriginalAxisEmbeddedConformalDisk
import TwoAxisHelicoid.PaperConformalLogSheetRegularity
import TwoAxisHelicoid.PaperLogQuadrantPhysicalSlope

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every actual log sheet in a sufficiently low cone of the isolated
normal-axis leaf is a smooth immersion, and its height has arbitrarily
small logarithmic derivative. Its parameter transition into the global
conformal disk is itself smooth and has distortion at most four. -/
theorem raw_normal_original_axis_log_sheets_smooth_with_small_height_derivative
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
    {κ:ℝ}(kp:0<κ):
    ∃θ:ℝ,0<θ ∧ ∀(P:E3→L[ℝ]ℂ),(∀v,‖P v‖≤‖v‖) →
      (∀v,‖v‖≤‖P v‖+|inner ℝ v m|) → ∀(Q:ℂ→E3),Continuous Q → (∀z,Q z∈A.leaf m) →
      ∀(U:Set ℂ),IsOpen U → ∀p:ℂ,p≠0 →
      (∀z∈U,inner ℝ (Q z) m<θ*‖Q z‖ ∧ P (Q z)=Complex.exp z*p) →
      ∃G Z,Continuous (G:ℂ→ℂ) ∧ (∀z,G z∈complexUnitDisk ∧ (Z:ℂ→E3) (G z)=Q z) ∧
        (∀w∈complexUnitDisk,HarmonicAt Z w ∧
          (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w)) ∧
        ∀z∈U,ContDiffAt ℝ ∞ G z ∧ Injective (fderiv ℝ G z) ∧
          (∀v:ℂ,‖fderiv ℝ G z v‖^2≤4*|(fderiv ℝ G z).det| *‖v‖^2) ∧
          ContDiffAt ℝ ∞ Q z ∧ Injective (fderiv ℝ Q z) ∧
          ∀v:ℂ,P (fderiv ℝ Q z v)=v*(Complex.exp z*p) ∧
            |inner ℝ (fderiv ℝ Q z v) m|≤κ*inner ℝ (Q z) m*‖v‖:=by
  obtain ⟨reg,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  have nz(y:E3)(yl:y∈A.leaf m):y≠0:=by intro e;have h:=(side y yl).1;simp [e] at h
  obtain ⟨K,Kp,sl⟩:=A.quadratic_decay_uniform_log_height_slope cp quad shrinks finer iso hits outside
  have tilt(y:E3)(yl:y∈A.leaf m):∀u∈A.tangentPlane y,‖y‖*|inner ℝ (coordinateToEuclidean u) m|≤
      (K*inner ℝ y m)*‖coordinateToEuclidean u‖:=by
    have eq:A.leaf y=A.leaf m:=(A.leaf_eq_or_disjoint _ _).resolve_right
      (fun h=>Set.disjoint_left.mp h (A.mem_leaf_self y) yl)
    exact sl y (A.leaf_subset_regular reg yl) (nz y yl) m (fun v hv=>(side v (eq ▸ hv)).1)
  let ξ:=min (κ/2) (1/4)
  have xp:0<ξ:=lt_min (half_pos kp) (by norm_num)
  obtain ⟨η,ep,sharp⟩:=raw_normal_original_axis_log_height_slope_tends_to_zero s horizontal vertical finer shrinks A
    iso blowup regular hits outside N nc unit orth m axis flat cp quad xp
  let θ:=min η (min 1 (2*K)⁻¹)
  have K2:0<2*K:=by positivity
  have θp:0<θ:=lt_min ep (lt_min zero_lt_one (inv_pos.mpr K2))
  refine ⟨θ,θp,?_⟩
  intro P np split Q cq members U op p pn spec
  obtain ⟨Z,emb,ran,geo⟩:=raw_normal_original_axis_global_embedded_conformal_disk s horizontal vertical finer shrinks A
    iso blowup regular hits outside N nc unit orth m axis flat
  have zl(w:ℂ)(hw:w∈complexUnitDisk):Z w∈A.leaf m:=ran ▸ mem_range_self (⟨w,hw⟩:complexUnitDisk)
  have bounds(z:ℂ)(hz:z∈U)(w:ℂ)(hw:w∈complexUnitDisk)(same:Z w=Q z):
      ∃b:ℝ,0<b ∧ ∀v:ℂ,(b/2)*‖v‖≤‖fderiv ℝ (P ∘ Z) w v‖ ∧ ‖fderiv ℝ (P ∘ Z) w v‖≤b*‖v‖:=by
    have shr:θ≤(2*K)⁻¹:=(min_le_right _ _).trans (min_le_right _ _)
    have low:inner ℝ (Q z) m<(2*K)⁻¹*‖Q z‖:=(spec z hz).1.trans_le (mul_le_mul_of_nonneg_right shr (norm_nonneg _))
    have h:2*K*inner ℝ (Z w) m≤‖Z w‖:=by
      rw [same];have b:=mul_le_mul_of_nonneg_left low.le K2.le
      simpa only [←mul_assoc,mul_inv_cancel₀ K2.ne',one_mul] using b
    exact (conformal_disk_projection_singular_bounds finer A regular reg Z m P np split zl geo tilt hw
      (nz _ (zl w hw)) h).2
  obtain ⟨G,cg,gz,all⟩:=smooth_physical_log_sheet_via_conformal_disk Z Q P cq emb (fun z=>ran ▸ members z)
    (fun w hw=>(geo w hw).1) op pn (fun z hz=>(spec z hz).2) bounds
  refine ⟨G,Z,cg,gz,geo,?_⟩
  intro z hz
  obtain ⟨sg,ig,dg,sq,iq,dq⟩:=all z hz
  refine ⟨sg,ig,dg,sq,iq,fun v=>⟨dq v,?_⟩⟩
  let T:=innerSL ℝ m
  have act(y:E3):T y=inner ℝ y m:=by change inner ℝ m y=inner ℝ y m;exact real_inner_comm _ _
  have sharpLow:inner ℝ (Q z) m<η*‖Q z‖:=(spec z hz).1.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have ht:=sharp (Q z) (members _) sharpLow (surfaceCartesianEquiv (fderiv ℝ Q z v))
    (raw_physical_sheet_tangent finer A regular reg Q op (fun t th=>(all t th).2.2.2.1) (fun t _=>members t) hz v)
  rw [surfaceEuclidean_toCartesian] at ht
  have hp:= (side _ (members z)).1
  have th:θ≤1:=(min_le_right _ _).trans (min_le_left _ _)
  have htlow:inner ℝ (Q z) m≤‖Q z‖:=by
    simpa only [one_mul] using (spec z hz).1.le.trans (mul_le_mul_of_nonneg_right th (norm_nonneg _))
  have small:2*ξ*T (Q z)≤‖Q z‖:=by
    rw [act];have pr:=mul_le_mul_of_nonneg_right (show ξ≤1/4 from min_le_right _ _) hp.le;linarith
  have pr:‖P (fderiv ℝ Q z v)‖=‖P (Q z)‖*‖v‖:=by rw [dq,(spec z hz).2,norm_mul,mul_comm]
  have ds:=log_sheet_physical_height_direction_bound P T np (fun y=>act y ▸ split y) xp.le (act _ ▸ hp)
    (nz _ (members z)) small (by simpa only [act] using ht) pr
  rw [act,act] at ds
  have bb:2*ξ≤κ:=by linarith [show ξ≤κ/2 from min_le_left _ _]
  exact ds.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bb hp.le) (norm_nonneg _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_normal_original_axis_log_sheets_smooth_with_small_height_derivative
