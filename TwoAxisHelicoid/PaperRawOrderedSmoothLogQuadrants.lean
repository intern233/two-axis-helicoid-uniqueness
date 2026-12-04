import TwoAxisHelicoid.PaperRawEmbeddedOutwardQuadrants
import TwoAxisHelicoid.PaperRawLogSheetsSmoothWithHeightDerivative
import TwoAxisHelicoid.PaperOrdinaryLogQuadrantCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Complex Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

set_option maxHeartbeats 650000 in
/-- An actual outward multigraph in the normal-axis alternative, in an
ordinary complex logarithmic coordinate. Successive sheets are strictly
ordered, the graph is smooth with arbitrarily small relative height
derivative, and its parameter transition to a genuine conformal harmonic
disk has bounded distortion. -/
theorem raw_original_axis_ordered_smooth_log_quadrants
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
    {β R ε κ:ℝ}(bp:0<β)(b1:β<1)(rp:0<R)(ep:0<ε)(kp:0<κ):
    ∃(P:E3→L[ℝ]ℂ)(k:ℝ)(u:ℂ→ℝ)(Y Z:ℂ→E3)(G:ℂ→ℂ),
      |k|=2*Real.pi ∧ Continuous Y ∧ Continuous G ∧ (∀z,Y z∈A.leaf m ∧ G z∈complexUnitDisk ∧ Z (G z)=Y z) ∧
      (∀w∈complexUnitDisk,HarmonicAt Z w ∧
        (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w)) ∧
      ∀z:ℂ,0<z.re→0<z.im/k→
        (Y z=((normalReferencePlaneCoordinates flat.1 (Complex.exp z*(R:ℂ))):E3)+u z • m) ∧
        P (Y z)=Complex.exp z*(R:ℂ) ∧ u z=inner ℝ (Y z) m ∧
        0<u (z+(k:ℂ)*I) ∧ u (z+(k:ℂ)*I)<u z ∧ u z<ε*Real.exp (β*(z.re+1)) ∧
        ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z) ∧
        (∀v:ℂ,‖fderiv ℝ u z v‖≤κ*u z*‖v‖) ∧ ContDiffAt ℝ ∞ G z ∧ Injective (fderiv ℝ G z) ∧
        ∀v:ℂ,‖fderiv ℝ G z v‖^2≤4*|(fderiv ℝ G z).det| *‖v‖^2:=by
  obtain ⟨θ,θp,regularity⟩:=raw_normal_original_axis_log_sheets_smooth_with_small_height_derivative
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad kp
  let e:=min ε (θ*R/Real.exp β)
  have epos:0<e:=lt_min ep (div_pos (mul_pos θp rp) (Real.exp_pos _))
  obtain ⟨P,k,Q,np,split,ker,pcoord,ak,emb,qprop,qdec⟩:=raw_normal_original_axis_embedded_sublinear_outward_quadrants
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad bp b1 rp epos
  have kn:k≠0:=by intro h;rw [h,abs_zero] at ak;nlinarith [Real.pi_pos]
  let c:=closedLogQuadrantCoordinates k
  let Y:=Q ∘ c
  have cy:Continuous Y:=Q.continuous.comp (closedLogQuadrantCoordinates_continuous k)
  let U:={z:ℂ|0<z.re ∧ 0<z.im/k}
  have op:IsOpen U:=(isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_const (continuous_im.div_const k))
  have pr(z:ℂ)(hz:z∈U):P (Y z)=Complex.exp z*(R:ℂ):=by
    change P (Q (closedLogQuadrantCoordinates k z))=_
    rw [(qprop _).2.1,closedLogQuadrantCoordinates_linear kn hz.1.le hz.2.le]
  have height(z:ℂ)(hz:z∈U):inner ℝ (Y z) m<e*Real.exp (β*(z.re+1)):=by
    have b:=(qprop (c z)).2.2.2
    change inner ℝ (Y z) m<e*Real.exp (β*(max 0 z.re+1)) at b
    rwa [max_eq_right hz.1.le] at b
  have low(z:ℂ)(hz:z∈U):inner ℝ (Y z) m<θ*‖Y z‖:=by
    have le:=sublinear_log_height_stays_in_cone hz.1.le b1.le rp θp (show e≤θ*R/Real.exp β from min_le_right _ _) (height z hz)
    have n:‖P (Y z)‖=Real.exp z.re*R:=by rw [pr z hz,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    rw [←n] at le
    exact le.trans_le (mul_le_mul_of_nonneg_left (np _) θp.le)
  have mem(z:ℂ):Y z∈A.leaf m:=(qprop (c z)).1
  obtain ⟨G,Z,cg,gg,geo,ggder⟩:=regularity P np split Y cy mem U op (R:ℂ) (Complex.ofReal_ne_zero.mpr rp.ne')
    (fun z hz=>⟨low z hz,pr z hz⟩)
  let T:=innerSL ℝ m
  have act(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  let u:=T ∘ Y
  have order:=embedded_log_quadrant_strict_height_order Q emb.injective P T (fun v=>act v ▸ split v) ak
    (fun z=>(qprop z).2.1) (fun z=>act _ ▸ (qprop z).2.2.1)
    (fun r a ap=>by obtain ⟨N,hn⟩:=qdec r a ap;exact ⟨N,fun z hr hs=>act _ ▸ hn z hr hs⟩)
  refine ⟨P,k,u,Y,Z,G,ak,cy,cg,fun z=>⟨mem z,gg z⟩,geo,?_⟩
  intro z x y
  have hz:z∈U:=⟨x,y⟩
  obtain ⟨sg,ig,dg,sy,iy,dy⟩:=ggder z hz
  have eqY:=normal_complex_projection_height_reconstruction m flat.1 P ker pcoord (Y z)
  rw [pr z hz] at eqY
  have val(w:ℂ):u w=inner ℝ (Y w) m:=act _
  have turn:=closedLogQuadrantCoordinates_turn kn z y.le
  have dec:u (z+(k:ℂ)*I)<u z:=by
    change T (Q (closedLogQuadrantCoordinates k (z+(k:ℂ)*I)))<T (Q (c z))
    rw [turn];exact order _ _
  have ub:= (height z hz).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le)
  refine ⟨(val z) ▸ eqY,pr z hz,val z,(val _) ▸ (qprop (c _)).2.2.1,dec,(val _) ▸ ub,
    T.contDiff.contDiffAt.comp z sy,sy,iy,?_,sg,ig,dg⟩
  intro v
  have du:=T.hasFDerivAt.comp z (sy.differentiableAt (by simp)).hasFDerivAt
  change ‖fderiv ℝ (T ∘ Y) z v‖≤_
  rw [du.fderiv,ContinuousLinearMap.comp_apply,Real.norm_eq_abs,act,val]
  exact (dy v).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_ordered_smooth_log_quadrants
