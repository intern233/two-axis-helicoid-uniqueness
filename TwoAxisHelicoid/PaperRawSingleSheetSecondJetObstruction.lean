import TwoAxisHelicoid.PaperRawMinimalLogHornPair
import TwoAxisHelicoid.PaperFiniteSeparationContradiction

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval RealInnerProductSpace

/-- An isolated original normal axis in the quadratic branch forces a
specific actual low sheet whose physical second jets would fail every
eventual quadratic-scale bound. -/
theorem raw_original_axis_single_sheet_obstructs_log_hessian_bound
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

    : ∃(P:E3→L[ℝ]ℂ)(α X:ℝ)(Y:ℂ→E3),
      (∀v,‖P v‖≤‖v‖) ∧ (∀v,‖v‖≤‖P v‖+|inner ℝ v m|) ∧
      (∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧ (∀w:ℂ,P ((normalReferencePlaneCoordinates flat.1 w):E3)=w) ∧
      0 < α ∧ 2≤X ∧ Continuous Y ∧ (∀z,Y z∈A.leaf m) ∧
      let h(w:ℂ):=inner ℝ (Y w) m
      (∀z∈logAngularHorn α X,P (Y z)=Complex.exp z ∧ 0 < h z ∧ h z≤Real.exp (z.re/2) ∧
        ContDiffAt ℝ ∞ Y z ∧ ContDiffAt ℝ ∞ h z ∧ (∀v:ℂ,|fderiv ℝ h z v|≤h z*‖v‖) ∧
          physicalLogMinimalEquation h z) ∧
      ∀C:ℝ,0≤C → ¬∀ᶠ x:ℝ in atTop,∀z∈logAngularHorn α X,z.re=x →
        ∀i j,|parabolicD i (parabolicD j h) z|≤C*Real.exp x:=by
  obtain ⟨P,α,X,Lo,Hi,np,split,ker,jp,ap,x2,cl,_,mem,sm,order,finite⟩:=
    raw_original_axis_smooth_minimal_log_horn_pair s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad
  let u(w:ℂ):=inner ℝ (Hi w) m
  let v(w:ℂ):=inner ℝ (Lo w) m
  have high:=sm Hi (Or.inr rfl)
  have low:=sm Lo (Or.inl rfl)
  have nm(i:Fin 2):‖parabolicBasis i‖=1:=by fin_cases i <;> simp [parabolicBasis]
  refine ⟨P,α,X,Lo,np,split,ker,jp,ap,x2,cl,fun z=>(mem z).1,low,?_⟩
  intro B bp hess
  obtain ⟨C,inte⟩:=finite (X+1) (by linarith)
  apply finite_integrated_log_sheet_separation_impossible (u:=u) (v:=v) (X:=X) (α:=α) (H:=B) (by linarith)
    ap bp _ hess (show X < X+1 by linarith) inte
  intro z hz
  obtain ⟨_,_,h₁,_,su,pu,eu⟩:=high z hz
  obtain ⟨_,_,h₂,_,sv,pv,ev⟩:=low z hz
  refine ⟨su,sv,order z hz,eu,ev,?_⟩
  intro i
  have d₁:=pu (parabolicBasis i)
  have d₂:=pv (parabolicBasis i)
  rw [nm,mul_one] at d₁ d₂
  exact ⟨d₁.trans h₁,d₂.trans h₂⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_single_sheet_obstructs_log_hessian_bound
