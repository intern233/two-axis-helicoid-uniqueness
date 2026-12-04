import TwoAxisHelicoid.PaperRawAxisNormalizedFlux
import TwoAxisHelicoid.PaperOpenPhysicalSheetFlux
import TwoAxisHelicoid.PaperGraphFluxCubicError
import TwoAxisHelicoid.PaperLogFluxErrorDecay
import Mathlib.Analysis.Complex.Convex

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The actual global conjugate height, normalized on the physical
axis, satisfies the signed conormal equations on all ordered angular
quadrants. Both errors against the planar quarter-turn have an
explicit, radially integrable majorant when β < 2/3. -/
theorem raw_original_axis_ordered_quadrant_flux_with_radial_error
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
    : ∃(φ:E3→ℝ)(Z:ℂ→E3)(F:ℂ→ℂ)(b:ℝ),Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)) ∧
      range (fun w:complexUnitDisk=>Z (w:ℂ))=A.leaf m ∧
      (∀z∈complexUnitDisk,HarmonicAt Z z ∧ (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧
        ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)) ∧
      AnalyticOnNhd ℂ F complexUnitDisk ∧
      (∀z∈complexUnitDisk,(F z).re=inner ℝ (Z z) m ∧ (F z).im=φ (Z z)+b) ∧
      ContinuousOn φ (A.leaf m) ∧ (∀r:ℝ,0<r→φ (r • m)=0) ∧
      ∀(β R ε κ:ℝ),0<β→β<1→0<R→0<ε→0<κ→
      ∃(k σ:ℝ)(u:ℂ→ℝ)(Y:ℂ→E3),|k|=2*Real.pi ∧ (σ=1 ∨ σ= -1) ∧ Continuous Y ∧
        (∀z,Y z∈A.leaf m) ∧ ∀z:ℂ,0<z.re→0<z.im/k →
        let W:=Real.sqrt (1+((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/‖Complex.exp z*(R:ℂ)‖^2)
        let B:=((κ*ε)^3*Real.exp (3*β)/R^2)*Real.exp ((3*β-2)*z.re)
        Y z=((normalReferencePlaneCoordinates flat.1 (Complex.exp z*(R:ℂ))):E3)+u z • m ∧
        0<u (z+(k:ℂ)*I) ∧ u (z+(k:ℂ)*I)<u z ∧ u z<ε*Real.exp (β*(z.re+1)) ∧
        ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ (φ ∘ Y) z ∧
        W * fderiv ℝ (φ ∘ Y) z 1= -σ*fderiv ℝ u z I ∧ W*fderiv ℝ (φ ∘ Y) z I=σ*fderiv ℝ u z 1 ∧
        |σ*fderiv ℝ (φ ∘ Y) z 1+fderiv ℝ u z I|≤B ∧ |σ*fderiv ℝ (φ ∘ Y) z I-fderiv ℝ u z 1|≤B:=by
  obtain ⟨φ,Z,F,b,emb,ran,geo,an,rep,cφ,base,_⟩:=raw_normal_original_axis_global_axis_normalized_flux
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  refine ⟨φ,Z,F,b,emb,ran,geo,an,rep,cφ,base,?_⟩
  intro β R ε κ bp b1 rp ep kp
  obtain ⟨_,k,u,Y,_,_,ak,cY,_,mem,_,data⟩:=raw_original_axis_ordered_smooth_log_quadrants
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad bp b1 rp ep kp
  let U:={z:ℂ|0<z.re ∧ 0<z.im/k}
  have ou:IsOpen U:=(isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const (continuous_im.div_const k))
  have kn:k≠0:=by intro hz;rw [hz,abs_zero] at ak;linarith [Real.pi_pos]
  have conn:IsPreconnected U:=by
    rcases lt_or_gt_of_ne kn with neg|pos
    · have eq:U={z:ℂ|0<z.re}∩{z:ℂ|z.im<0}:=by ext z;change (0<z.re ∧ 0<z.im/k) ↔ _;simp only [div_pos_iff,not_lt_of_ge neg.le,neg,and_false,false_or,and_true,mem_inter_iff,mem_ofPred_eq]
      exact eq ▸ ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
    · have eq:U={z:ℂ|0<z.re}∩{z:ℂ|0<z.im}:=by ext z;change (0<z.re ∧ 0<z.im/k) ↔ _;simp only [div_pos_iff_of_pos_right pos,mem_inter_iff,mem_ofPred_eq]
      exact eq ▸ ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  let pts(z:ℂ)(hz:z∈U):=data z hz.1 hz.2
  obtain ⟨σ,sign,flux⟩:=connected_realized_log_sheet_flux m flat.1 Y Z F φ R b rp emb geo an rep cY
    (fun z=>ran ▸ (mem z).1) u U ou conn (fun z hz=>⟨(pts z hz).2.2.2.2.2.2.2.1,(pts z hz).2.2.2.2.2.2.1⟩)
    (fun z hz=>(pts z hz).1)
  refine ⟨k,σ,u,Y,ak,sign,cY,fun z=>(mem z).1,?_⟩
  intro z x y
  obtain ⟨form,_,_,low,order,height,su,_,_,deriv,_,_,_⟩:=pts z ⟨x,y⟩
  obtain ⟨sφ,radial,angular⟩:=flux z ⟨x,y⟩
  have pos:0<u z:=low.trans order
  have S:0<‖Complex.exp z*(R:ℂ)‖^2:=sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr rp.ne')))
  have dx:|fderiv ℝ u z 1|≤κ*u z:=by simpa only [Real.norm_eq_abs,norm_one,mul_one] using deriv 1
  have dy:|fderiv ℝ u z I|≤κ*u z:=by simpa only [Real.norm_eq_abs,Complex.norm_I,mul_one] using deriv I
  obtain ⟨ex,ey⟩:=log_minimal_graph_flux_cubic_error S (mul_nonneg kp.le pos.le) dx dy sign radial angular
  have bd:=cubic_log_height_error_majorant z rp kp ep pos.le height.le
  exact ⟨form,low,order,height,su,sφ,radial,angular,ex.trans bd,ey.trans bd⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_ordered_quadrant_flux_with_radial_error
