import TwoAxisHelicoid.PaperOrderedTwoSidedLogHorn
import TwoAxisHelicoid.PaperFiniteSeparationCenterRays

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval RealInnerProductSpace

/-- The actual isolated-axis leaf carries two strictly ordered
continuous overlapping sheets on a two-sided superlinear logarithmic
horn, with the certified finite radial separation integral on every
interior center ray tail. -/
theorem raw_original_axis_ordered_two_sided_horn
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

    : ∃(P:E3→L[ℝ]ℂ)(α X:ℝ)(Lo Hi:ℂ→E3),
      (∀v,‖P v‖≤‖v‖) ∧ (∀v,‖v‖≤‖P v‖+|inner ℝ v m|) ∧
      (∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧ (∀w:ℂ,P ((normalReferencePlaneCoordinates flat.1 w):E3)=w) ∧
      0 < α ∧ 2≤X ∧ (∀z,Lo z∈A.leaf m ∧ Hi z∈A.leaf m) ∧
      ContinuousOn Lo (logAngularHorn α X) ∧ ContinuousOn Hi (logAngularHorn α X) ∧
      (∀z∈logAngularHorn α X,P (Lo z)=Complex.exp z ∧ P (Hi z)=Complex.exp z ∧
        inner ℝ (Lo z) m < inner ℝ (Hi z) m ∧ inner ℝ (Hi z) m≤Real.exp (z.re/2)) ∧
      ∀x:ℝ,X < x → ∃B:ℝ,∀t:ℝ,0≤t →
        (∫s in (0:ℝ)..t,inner ℝ (Hi ((x+s:ℝ):ℂ)) m-inner ℝ (Lo ((x+s:ℝ):ℂ)) m)≤B:=by
  obtain ⟨P,np,split,ker,exactP⟩:=complex_projection_normal_plane_coordinate_estimates m flat.1
  obtain ⟨a,b,start,finite⟩:=raw_original_axis_ordered_center_rays_with_finite_separation s horizontal vertical finer shrinks
    A iso blowup regular hits outside N nc unit orth m axis flat cp quad P ker exactP
  obtain ⟨δ,dp,loc⟩:=raw_original_axis_low_physical_projection_local_homeomorph s horizontal vertical finer shrinks
    A iso blowup regular hits outside N nc unit orth m axis flat cp quad P np split
  obtain ⟨α,X₀,ap,x1,lift⟩:=raw_original_axis_superlinear_angular_lifts s horizontal vertical finer shrinks
    A iso blowup regular hits outside N nc unit orth m axis flat cp quad P np split ker
  let X:=max 2 (max X₀ (1-2*Real.log δ))
  have x2:2≤X:=le_max_left _ _
  have xg:X₀≤X:=(le_max_left _ _).trans (le_max_right _ _)
  have room(x:ℝ)(hx:X < x):Real.exp (x/2) < δ*Real.exp x:=by
    rw [←Real.exp_log dp,←Real.exp_add];apply Real.exp_lt_exp.mpr
    have b:1-2*Real.log δ≤X:=(le_max_right _ _).trans (le_max_right _ _)
    linarith
  let p(v:↥(A.leaf m)):=P (v:E3)
  let h(v:↥(A.leaf m)):=inner ℝ (v:E3) m
  have sep(u v:↥(A.leaf m))(same:p u=p v)(t:h u=h v):u=v:=by
    apply Subtype.ext
    have e:=normal_complex_projection_height_reconstruction m flat.1 P ker exactP (u:E3)
    have f:=normal_complex_projection_height_reconstruction m flat.1 P ker exactP (v:E3)
    change P (u:E3)=P v at same
    change inner ℝ (u:E3) m=inner ℝ (v:E3) m at t
    exact e.trans (by rw [same,t];exact f.symm)
  obtain ⟨L₀,H₀,gr⟩:=ordered_two_sided_log_horn p h (P.continuous.comp continuous_subtype_val)
    (continuous_subtype_val.inner continuous_const) (α:=α) (le_trans (by norm_num : (1:ℝ)≤2) x2) dp loc sep
    a b a.continuous.continuousOn b.continuous.continuousOn (by
      intro x hx
      obtain ⟨pa,pb,ord,bd⟩:=start x (x2.trans_lt hx)
      refine ⟨pa.trans pb.symm,ord,ord.le.trans bd,bd,?_⟩
      change Real.exp x≤‖P (a x)‖
      rw [pa,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos x)])
    room (fun x hx=>lift x (xg.trans hx.le))
  classical
  let Ω:=logAngularHorn α X
  let ext(F:C(Ω,↥(A.leaf m)))(z:ℂ):E3:=if hz:z∈Ω then (F ⟨z,hz⟩:E3) else (b 0:E3)
  have ev(F:C(Ω,↥(A.leaf m)))(z:Ω):ext F z=(F z:E3):=by simp only [ext,dite_eq_left z.2]
  have mem(F:C(Ω,↥(A.leaf m)))(z:ℂ):ext F z∈A.leaf m:=by
    by_cases hz:z∈Ω
    · rw [ev F ⟨z,hz⟩];exact (F ⟨z,hz⟩).2
    · rw [show ext F z=(b 0:E3) from by simp only [ext,dite_eq_right hz] ];exact (b 0).2
  have con(F:C(Ω,↥(A.leaf m))):ContinuousOn (ext F) Ω:=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun z:Ω=>ext F z)
    simp_rw [ev]
    exact continuous_subtype_val.comp F.continuous
  refine ⟨P,α,X,ext L₀,ext H₀,np,split,ker,exactP,ap,x2,fun z=>⟨mem _ z,mem _ z⟩,con _,con _,?_,?_⟩
  · intro z hz
    let v:Ω:=⟨z,hz⟩
    obtain ⟨pl,ph,ord,bd,_⟩:=gr v
    change P (ext L₀ v)=_ ∧ P (ext H₀ v)=_ ∧ inner ℝ (ext L₀ v) m < inner ℝ (ext H₀ v) m ∧ _≤_
    rw [ev,ev]
    have pa:=(start z.re (x2.trans_lt hz.1)).1
    change P (L₀ v)=Complex.exp (z.im • I)*P (a z.re) at pl
    rw [pa,Complex.ofReal_exp,←Complex.exp_add,Complex.real_smul] at pl
    have e:(z.im:ℂ)*I+z.re=z:=by apply Complex.ext <;> simp
    rw [e] at pl
    exact ⟨pl,ph.trans pl,ord,bd⟩
  intro x hx
  obtain ⟨B,cert⟩:=finite x (x2.trans_lt hx)
  refine ⟨B,?_⟩
  intro t pt
  apply le_trans _ (cert t pt)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le pt] at hs
  have sx:X < x+s:=by linarith [hs.1]
  let z:ℂ:=((x+s:ℝ):ℂ)
  have hz:z∈Ω:=by
    refine ⟨sx,?_⟩
    change |(0:ℝ)| < (x+s)*(x+s)^α
    rw [abs_zero]
    have p:0 < x+s:=by linarith
    exact mul_pos p (Real.rpow_pos_of_pos p _)
  let v:Ω:=⟨z,hz⟩
  obtain ⟨l,r⟩:=(gr v).2.2.2.2 (by rfl)
  change inner ℝ (ext H₀ v) m-inner ℝ (ext L₀ v) m=_
  rw [ev,ev,l,r]
  rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_ordered_two_sided_horn
