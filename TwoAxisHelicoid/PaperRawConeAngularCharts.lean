import TwoAxisHelicoid.PaperRawUniformDifferentiableUnitSheets

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- On all sufficiently low positive cones, the *actual intersection*
through any leaf point extends by a uniform quarter radian in either
direction. On that curve the log-radius derivative in the Lipschitz
sense is arbitrarily small, uniformly at every spatial radius. -/
theorem raw_original_axis_low_cones_have_uniform_angular_arcs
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
    (P:E3→L[ℝ]ℂ)(np:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v m|)
    (ker:∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)){ν:ℝ}(vp:0<ν):
    ∃θ:ℝ,0<θ ∧ ∀d:ℝ,0<d→d<θ→∀y∈A.leaf m,inner ℝ y m=d*‖P y‖ →
      let J:=Icc (-(1/4):ℝ) (1/4)
      ∃(g:C(J,ℝ))(Y:C(J,E3)),g ⟨0,by constructor <;> norm_num⟩=0 ∧ Y ⟨0,by constructor <;> norm_num⟩=y ∧
        (∀t:J,Y t∈A.leaf m ∧ P (Y t)=Complex.exp (⟨g t,(t:ℝ)⟩:ℂ)*P y ∧ inner ℝ (Y t) m=d*‖P (Y t)‖) ∧
        ∀t s:J,|g t-g s|≤ν*|(t:ℝ)-(s:ℝ)|:=by
  let κ:=min (ν/2) (1/4)
  have kp:0<κ:=lt_min (half_pos vp) (by norm_num)
  obtain ⟨θ,θp,disks⟩:=raw_original_axis_uniform_differentiable_unit_log_sheets s horizontal vertical finer
    shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad P np split ker kp
  obtain ⟨_,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  refine ⟨θ,θp,?_⟩
  intro d dp dt y yl cone
  have py:0<‖P y‖:=by
    have hy:0<d*‖P y‖:=cone ▸ (side y yl).1
    exact pos_of_mul_pos_right hy dp.le
  obtain ⟨F,H,cf,Fo,gr,dif⟩:=disks y yl (cone.trans_lt (mul_lt_mul_of_pos_right dt py))
  let J:=Icc (-(1/4):ℝ) (1/4)
  have o:(0:ℝ)∈J:=by constructor <;> norm_num
  obtain ⟨g,g0,eq,bd,_⟩:=relative_height_derivative_gives_cone_log_level kp.le
    ((min_le_right _ _).trans (by norm_num : (1/4:ℝ)≤1/2))
    (fun z _=>(gr z).2.2) (fun z hz=>(dif z hz).2.2.1.differentiableAt (by simp)) (fun z hz=>(dif z hz).2.2.2)
  let v(t:J):ℂ:=⟨g t,(t:ℝ)⟩
  have cv:Continuous v:=by
    have exactV:v=fun t:J=>(g t:ℂ)+((t:ℝ):ℂ)*I:=by funext t;apply Complex.ext <;> simp [v]
    rw [exactV];exact (Complex.continuous_ofReal.comp g.continuous).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  let Y:C(J,E3):=⟨F ∘ v,cf.comp cv⟩
  have vz:v ⟨0,o⟩=0:=by apply Complex.ext <;> simp [v,g0]
  have vsmall(t:J):v t∈ball (0:ℂ) 1:=by
    apply mem_ball_zero_iff.mpr
    have r:|g t|≤1/4:=abs_le.mpr (eq t).1
    have i:|(t:ℝ)|≤1/4:=abs_le.mpr t.2
    have b:=Complex.norm_le_abs_re_add_abs_im (v t)
    change ‖v t‖≤|g t|+|(t:ℝ)| at b
    linarith
  have h0:H 0=inner ℝ y m:=(gr 0).2.1.trans (congrArg (fun z:E3=>inner ℝ z m) Fo)
  refine ⟨g,Y,g0,(congrArg F vz).trans Fo,fun t=>⟨(gr _).1,(dif _ (vsmall t)).1,?_⟩,?_⟩
  · change inner ℝ (F (v t)) m=d*‖P (F (v t))‖
    rw [←(gr (v t)).2.1,(dif _ (vsmall t)).1,norm_mul,Complex.norm_exp]
    change H ⟨g t,(t:ℝ)⟩=d*(Real.exp (g t)*‖P y‖)
    rw [(eq t).2,h0,cone];ring
  · intro t s
    exact (bd t s).trans (mul_le_mul_of_nonneg_right (by linarith [show κ≤ν/2 from min_le_left _ _]) (abs_nonneg _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_low_cones_have_uniform_angular_arcs
