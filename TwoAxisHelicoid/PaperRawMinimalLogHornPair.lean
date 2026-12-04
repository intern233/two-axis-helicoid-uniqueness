import TwoAxisHelicoid.PaperContinuousLowHornPair
import TwoAxisHelicoid.PaperPhysicalLogEquationFromFlux
import TwoAxisHelicoid.PaperRawLogSheetsSmoothWithHeightDerivative
import TwoAxisHelicoid.PaperRawAxisNormalizedFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval RealInnerProductSpace

/-- Each of the two ordered realized horn sheets is smooth, has
controlled actual first derivatives in every direction, and satisfies
the unscaled physical logarithmic minimal graph equation. -/
theorem raw_original_axis_smooth_minimal_log_horn_pair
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
      0 < α ∧ 2≤X ∧ Continuous Lo ∧ Continuous Hi ∧ (∀z,Lo z∈A.leaf m ∧ Hi z∈A.leaf m) ∧
      (∀Y:ℂ→E3,Y=Lo ∨ Y=Hi →
        let h(w:ℂ):=inner ℝ (Y w) m
        ∀z∈logAngularHorn α X,P (Y z)=Complex.exp z ∧ 0 < h z ∧ h z≤Real.exp (z.re/2) ∧
          ContDiffAt ℝ ∞ Y z ∧ ContDiffAt ℝ ∞ h z ∧ (∀v:ℂ,|fderiv ℝ h z v|≤h z*‖v‖) ∧
          physicalLogMinimalEquation h z) ∧
      (∀z∈logAngularHorn α X,inner ℝ (Lo z) m < inner ℝ (Hi z) m) ∧
      ∀x:ℝ,X < x → ∃B:ℝ,∀t:ℝ,0≤t →
        (∫s in (0:ℝ)..t,inner ℝ (Hi ((x+s:ℝ):ℂ)) m-inner ℝ (Lo ((x+s:ℝ):ℂ)) m)≤B:=by
  obtain ⟨θ,tp,smooth⟩:=raw_normal_original_axis_log_sheets_smooth_with_small_height_derivative
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad (κ:=1) zero_lt_one
  obtain ⟨P,α,X,Lo,Hi,np,split,ker,jp,ap,x2,cl,ch,mem,data,finite⟩:=raw_original_axis_continuous_low_horn_pair
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad tp
  obtain ⟨φ,Z,F,b,emb,ran,geo,an,rep,_⟩:=raw_normal_original_axis_global_axis_normalized_flux
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  obtain ⟨_,_,side,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  let U:=logAngularHorn α X
  have op:IsOpen U:=isOpen_logAngularHorn ap X
  have conn:IsPreconnected U:=isPreconnected_logAngularHorn ap (by linarith)
  refine ⟨P,α,X,Lo,Hi,np,split,ker,jp,ap,x2,cl,ch,mem,?_,fun z hz=>(data z hz).2.2.1,finite⟩
  intro Y choice h
  have cy:Continuous Y:=choice.elim (fun e=>e ▸ cl) (fun e=>e ▸ ch)
  have yl(z:ℂ):Y z∈A.leaf m:=choice.elim (fun e=>e ▸ (mem z).1) (fun e=>e ▸ (mem z).2)
  have sheet(z:ℂ)(hz:z∈U):P (Y z)=Complex.exp z ∧ h z≤Real.exp (z.re/2) ∧ h z < θ*‖Y z‖:=by
    obtain ⟨a,b,o,g,lo,hi⟩:=data z hz
    rcases choice with rfl|rfl
    · exact ⟨a,o.le.trans g,lo⟩
    · exact ⟨b,g,hi⟩
  obtain ⟨_,_,_,_,_,sj⟩:=smooth P np split Y cy yl U op 1 one_ne_zero
    (fun z hz=>⟨(sheet z hz).2.2,by simpa only [mul_one] using (sheet z hz).1⟩)
  let T:=innerSL ℝ m
  have action(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  have hT:h=T ∘ Y:=funext fun w=>(action _).symm
  have sm(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ Y z ∧ ContDiffAt ℝ ∞ h z:=by
    have sy:=(sj z hz).2.2.2.1
    exact ⟨sy,hT ▸ T.contDiff.contDiffAt.comp z sy⟩
  have law:=physical_log_minimal_equation_of_realized_sheet m flat.1 Y Z F φ b emb geo an rep cy
    (fun w=>ran ▸ yl w) h U op conn sm (fun w hw=>by
      have orig:=normal_complex_projection_height_reconstruction m flat.1 P ker jp (Y w)
      rwa [(sheet w hw).1] at orig)
  intro z hz
  obtain ⟨pg,bd,_⟩:=sheet z hz
  refine ⟨pg,(side _ (yl z)).1,bd,(sm z hz).1,(sm z hz).2,?_,law z hz⟩
  intro v
  rw [hT,fderiv_comp z T.differentiableAt ((sm z hz).1.differentiableAt (by simp)),T.fderiv,
    ContinuousLinearMap.comp_apply,action]
  have d:=((sj z hz).2.2.2.2.2 v).2
  simpa only [one_mul,comp_apply,action] using d
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_smooth_minimal_log_horn_pair
