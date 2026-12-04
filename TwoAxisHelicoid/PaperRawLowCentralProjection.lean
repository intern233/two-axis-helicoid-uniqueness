import TwoAxisHelicoid.PaperIntrinsicSmoothSubmersion
import TwoAxisHelicoid.PaperProjectiveRadialKernel
import TwoAxisHelicoid.PaperRawSharpNormalHeightTilt

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Central projection from the origin separates nearby physical points
of the actual leaf in a whole low cone. In particular all nearby points
in the same positive radial direction coincide. -/
theorem raw_normal_original_axis_central_projection_locally_injective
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
    : ∃θ:ℝ,0<θ ∧ ∀(P:E3→L[ℝ]ℂ),(∀v,‖v‖≤‖P v‖+|inner ℝ v m|) →
      ∀y∈A.leaf m,inner ℝ y m<θ*‖y‖→
        ∃W:Set E3,IsOpen W ∧ y∈W ∧ InjOn (fun v:E3=>(inner ℝ v m)⁻¹ • P v) (W∩A.leaf m):=by
  obtain ⟨θ,θp,tilt⟩:=raw_normal_original_axis_log_height_slope_tends_to_zero s horizontal vertical finer shrinks A iso
    blowup regular hits outside N nc unit orth m axis flat cp quad (ε:=1/2) (by norm_num)
  obtain ⟨reg,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  let _:=A.intrinsicLeafTopology reg
  let M:=IntrinsicBlowdownLeaf A m
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=m)
  have emb:=A.single_leaf_position_isEmbedding finer reg (fun y hy=>regular y hy.2) hits N nc unit orth
    (fun y hy=>(side y hy).2)
  let T:=innerSL ℝ m
  have act(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  refine ⟨θ,θp,?_⟩
  intro P bd
  let f(v:E3):=(T v)⁻¹ • P v
  let U:={q:M|inner ℝ (X q) m<θ*‖X q‖}
  have split(v:E3):‖v‖≤‖P v‖+|T v|:=by rw [act];exact bd v
  have hp(q:M):0<T (X q):=(act _) ▸ (side _ q.mem_leaf).1
  have loc:IsLocalHomeomorphOn (fun q:M=>f (X q)) U:=by
    apply A.intrinsic_transverse_smooth_coordinate_locally_homeomorphic reg f U
    · intro q _
      exact (projective_coordinate_derivative_kernel P T split (hp q).ne').1.of_le (by simp)
    · intro q qu v vt killed
      let Y:=X q
      let V:=coordinateToEuclidean v
      let c:ℝ:=T V/T Y
      have rad:V=c • Y:=(projective_coordinate_derivative_kernel P T split (hp q).ne').2 _ |>.mp killed
      have sharp:=tilt Y q.mem_leaf qu v vt
      change ‖Y‖*|inner ℝ V m|≤(1/2*inner ℝ Y m)*‖V‖ at sharp
      rw [rad,real_inner_smul_left,abs_mul,abs_of_pos (side _ q.mem_leaf).1,norm_smul,Real.norm_eq_abs] at sharp
      have yz:0<‖Y‖:=norm_pos_iff.mpr (fun e=>by have h:=hp q;change 0<T Y at h;rw [e,map_zero] at h;exact lt_irrefl _ h)
      have cz:c=0:=by
        by_contra nz
        have pos:0 < abs c * inner ℝ Y m * ‖Y‖:=mul_pos (mul_pos (abs_pos.mpr nz) (side _ q.mem_leaf).1) yz
        nlinarith
      have gone:V=0:=by rw [rad,cz,zero_smul]
      exact (by have h:=congrArg surfaceCartesianEquiv gone;simpa only [V,surfaceCartesian_toEuclidean,map_zero] using h)
  intro y yl lo
  let q:M:=⟨y,yl⟩
  obtain ⟨e,qe,fe⟩:=loc q lo
  obtain ⟨W,op,Wpre⟩:=emb.isInducing.isOpen_iff.mp e.open_source
  have sub(v:E3)(vh:v∈W∩A.leaf m): (⟨v,vh.2⟩:M)∈e.source:=Wpre ▸ vh.1
  refine ⟨W,op,show q∈X ⁻¹' W from Wpre ▸ qe,?_⟩
  intro u hu v hv eq
  have equ:f u=f v:=by simpa only [f,act] using eq
  have same:(⟨u,hu.2⟩:M)=(⟨v,hv.2⟩:M):=by
    apply e.injOn (sub _ hu) (sub _ hv)
    rw [←fe]
    exact equ
  exact congrArg X same
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_normal_original_axis_central_projection_locally_injective
