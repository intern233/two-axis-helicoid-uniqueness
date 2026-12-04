import TwoAxisHelicoid.PaperLogHornTopology
import TwoAxisHelicoid.PaperRawOrderedTwoSidedHorn

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval RealInnerProductSpace

/-- The two actual sheets may be taken globally continuous as maps
to the same leaf, with arbitrarily small height-to-radius ratio on a
still superlinear horn; the same physical separation integral is bounded. -/
theorem raw_original_axis_continuous_low_horn_pair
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

    {θ:ℝ}(tp:0 < θ): ∃(P:E3→L[ℝ]ℂ)(α X:ℝ)(Lo Hi:ℂ→E3),
      (∀v,‖P v‖≤‖v‖) ∧ (∀v,‖v‖≤‖P v‖+|inner ℝ v m|) ∧
      (∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧ (∀w:ℂ,P ((normalReferencePlaneCoordinates flat.1 w):E3)=w) ∧
      0 < α ∧ 2≤X ∧ Continuous Lo ∧ Continuous Hi ∧ (∀z,Lo z∈A.leaf m ∧ Hi z∈A.leaf m) ∧
      (∀z∈logAngularHorn α X,P (Lo z)=Complex.exp z ∧ P (Hi z)=Complex.exp z ∧
        inner ℝ (Lo z) m < inner ℝ (Hi z) m ∧ inner ℝ (Hi z) m≤Real.exp (z.re/2) ∧
        inner ℝ (Lo z) m < θ*‖Lo z‖ ∧ inner ℝ (Hi z) m < θ*‖Hi z‖) ∧
      ∀x:ℝ,X < x → ∃B:ℝ,∀t:ℝ,0≤t →
        (∫s in (0:ℝ)..t,inner ℝ (Hi ((x+s:ℝ):ℂ)) m-inner ℝ (Lo ((x+s:ℝ):ℂ)) m)≤B:=by
  obtain ⟨P,α,X,Lo,Hi,np,split,ker,jp,ap,x2,mem,cl,ch,data,finite⟩:=raw_original_axis_ordered_two_sided_horn
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad
  obtain ⟨Y,XY,G,cG,inside,fix⟩:=retract_into_wider_logAngularHorn ap (le_trans (by norm_num : (1:ℝ)≤2) x2)
  let R:=max Y (1-2*Real.log θ)
  have XR:X < R:=XY.trans_le (le_max_left _ _)
  have sub:logAngularHorn (α/2) R⊆logAngularHorn (α/2) Y:=fun _ hz=>⟨(le_max_left _ _).trans_lt hz.1,hz.2⟩
  have same(z:ℂ)(hz:z∈logAngularHorn (α/2) R):G z=z:=fix z (sub hz)
  have original(z:ℂ)(hz:z∈logAngularHorn (α/2) R):z∈logAngularHorn α X:=same z hz ▸ inside z
  refine ⟨P,α/2,R,Lo ∘ G,Hi ∘ G,np,split,ker,jp,half_pos ap,x2.trans XR.le,
    cl.comp_continuous cG inside,ch.comp_continuous cG inside,fun z=>mem (G z),?_,?_⟩
  · intro z hz
    obtain ⟨p₁,p₂,ord,bd⟩:=data z (original _ hz)
    have room:Real.exp (z.re/2) < θ*Real.exp z.re:=by
      rw [←Real.exp_log tp,←Real.exp_add];apply Real.exp_lt_exp.mpr
      linarith [(le_max_right Y (1-2*Real.log θ)).trans_lt hz.1]
    have bound(q:E3)(pq:P q=Complex.exp z):Real.exp z.re≤‖q‖:=by simpa only [pq,Complex.norm_exp] using np q
    simp only [comp_apply,same z hz]
    exact ⟨p₁,p₂,ord,bd,(ord.le.trans bd).trans_lt (room.trans_le (mul_le_mul_of_nonneg_left (bound _ p₁) tp.le)),
      bd.trans_lt (room.trans_le (mul_le_mul_of_nonneg_left (bound _ p₂) tp.le))⟩
  intro x hx
  obtain ⟨B,bd⟩:=finite x (XR.trans hx)
  refine ⟨B,?_⟩
  intro t pt
  apply le_trans _ (bd t pt)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le pt] at hs
  have sx:R < x+s:=by linarith [hs.1]
  have xp:0 < x+s:=by linarith
  have hz:((x+s:ℝ):ℂ)∈logAngularHorn (α/2) R:=
    ⟨sx,by change |(0:ℝ)| < (x+s)*(x+s)^(α/2);rw [abs_zero];exact mul_pos xp (Real.rpow_pos_of_pos xp _)⟩
  dsimp only [comp_apply]
  rw [same _ hz]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_continuous_low_horn_pair
