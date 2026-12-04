import TwoAxisHelicoid.PaperRawFiniteSheetSeparationIntegral
import TwoAxisHelicoid.PaperExactNormalProjectionCoordinate

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval RealInnerProductSpace

/-- The unit-normalized ordered sheet gives two actual points above
the same radial projection exp(x), with bounded integrated gap on
every interior tail of that ray. -/
theorem raw_original_axis_ordered_center_rays_with_finite_separation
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

    (P:E3→L[ℝ]ℂ)(ker:∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m))
    (proj:∀z:ℂ,P ((normalReferencePlaneCoordinates flat.1 z):E3)=z):
    ∃a b:C(ℝ,↥(A.leaf m)),(∀x:ℝ,2 < x →
      P (a x)=(Real.exp x:ℝ) ∧ P (b x)=(Real.exp x:ℝ) ∧
      inner ℝ ((a x):E3) m < inner ℝ ((b x):E3) m ∧ inner ℝ ((b x):E3) m≤Real.exp (x/4)) ∧
      ∀x:ℝ,2 < x → ∃B:ℝ,∀t:ℝ,0≤t →
        (∫s in (0:ℝ)..t, inner ℝ ((b (x+s)):E3) m-inner ℝ ((a (x+s)):E3) m)≤B:=by
  obtain ⟨k,u,Y,ak,cY,mem,gr,integr⟩:=raw_original_axis_finite_sheet_separation_integral
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad
    (β:=1/8) (R:=1) (ε:=1) (κ:=1) (by norm_num) (by norm_num) zero_lt_one zero_lt_one zero_lt_one
  have kn:k≠0:=by intro h;rw [h,abs_zero] at ak;linarith [Real.pi_pos]
  have kk:Complex.exp (k • I)=1:=by
    have pos:0 < 2*Real.pi:=by positivity
    rcases abs_eq_abs.mp (ak.trans (abs_of_pos pos).symm) with e|e
    · rw [e,Complex.real_smul];push_cast;exact Complex.exp_two_pi_mul_I
    · rw [e,Complex.real_smul];push_cast;rw [neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  let z(x:ℝ):ℂ:=⟨x,3*k⟩
  let Z(x:ℝ):ℂ:=z x+k • I
  have y₀(x:ℝ):(z x).im/k=3:=by dsimp [z];field_simp
  have y₁(x:ℝ):(Z x).im/k=4:=by
    change ((z x).im+(k • I).im)/k=4
    simp only [z,Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one];field_simp;ring
  have cz:Continuous z:=by
    have e:z=(fun x:ℝ=>(x:ℂ)+(3*k) • I):=by funext x;apply Complex.ext <;> simp [z]
    rw [e];exact Complex.continuous_ofReal.add continuous_const
  have cZ:Continuous Z:=cz.add continuous_const
  let a:C(ℝ,↥(A.leaf m)):=⟨fun x=>⟨Y (Z x),mem _⟩,(cY.comp cZ).subtype_mk _⟩
  let b:C(ℝ,↥(A.leaf m)):=⟨fun x=>⟨Y (z x),mem _⟩,(cY.comp cz).subtype_mk _⟩
  have data(w:ℂ)(wx:0 < w.re)(wy:0 < w.im/k):P (Y w)=Complex.exp w ∧ inner ℝ (Y w) m=u w:=by
    obtain ⟨form,_⟩:=gr w wx wy
    rw [form]
    let E:=normalReferencePlaneCoordinates flat.1
    have e:inner ℝ ((E (Complex.exp w)):E3) m=0:=(normalReferencePlane_mem m _).mp (E _).property
    have zero:P (u w • m)=0:=(ker _).mpr ⟨u w,rfl⟩
    simp only [Complex.ofReal_one,mul_one,map_add,proj,zero,add_zero,inner_add_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,flat.1,one_pow]
    exact ⟨trivial,add_eq_right.mpr e⟩
  have expz(x:ℝ):Complex.exp (z x)=(Real.exp x:ℝ):=by
    have ez:z x=(x:ℂ)+3*(k • I):=by apply Complex.ext <;> simp [z]
    rw [ez,Complex.exp_add,show (3:ℂ)*(k • I)=(3:ℕ)*(k • I) by norm_num,Complex.exp_nat_mul,kk,one_pow,mul_one,Complex.ofReal_exp]
  have expZ(x:ℝ):Complex.exp (Z x)=(Real.exp x:ℝ):=by change Complex.exp (z x+k • I)=_;rw [Complex.exp_add,kk,mul_one,expz]
  have values(x:ℝ)(xp:2 < x):inner ℝ ((a x):E3) m=u (Z x) ∧ inner ℝ ((b x):E3) m=u (z x):=
    ⟨(data (Z x) (by simpa [Z,z] using (show 0 < x by linarith)) (by rw [y₁];norm_num)).2,
     (data _ (by change 0 < x;linarith) (by rw [y₀];norm_num)).2⟩
  refine ⟨a,b,?_,?_⟩
  · intro x hx
    have zero:0 < x:=by linarith
    obtain ⟨_,_,ord,ub,_⟩:=gr (z x) zero (by rw [y₀];norm_num)
    have vu:=values x hx
    rw [vu.1,vu.2]
    refine ⟨(data (Z x) (by simpa [Z,z] using zero) (by rw [y₁];norm_num)).1.trans (expZ x),
      (data (z x) zero (by rw [y₀];norm_num)).1.trans (expz x),ord,?_⟩
    have e:(1/8:ℝ)*((z x).re+1)≤x/4:=by change (1/8:ℝ)*(x+1)≤x/4;linarith
    exact (by simpa only [one_mul] using ub.le : u (z x)≤_).trans (Real.exp_le_exp.mpr e)
  intro x hx
  obtain ⟨B,bd⟩:=integr x (3*k) hx (by rw [show 3*k/k=3 by field_simp];norm_num)
  refine ⟨B,?_⟩
  intro t pt
  apply le_trans _ (bd t pt)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le pt] at hs
  obtain ⟨l,r⟩:=values (x+s) (by linarith [hs.1])
  dsimp only
  rw [l,r]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_ordered_center_rays_with_finite_separation
