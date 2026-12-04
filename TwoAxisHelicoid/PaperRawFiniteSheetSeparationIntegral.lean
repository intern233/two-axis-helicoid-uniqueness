import TwoAxisHelicoid.PaperLocalQuadrantSeparationIntegral
import TwoAxisHelicoid.PaperRawOrderedQuadrantFlux
import TwoAxisHelicoid.PaperRawGlobalLinearHeightFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval RealInnerProductSpace

/-- For an isolated normal original axis in the quadratic branch, the
true height separation of the two consecutive turns on the positive
leaf has bounded radial logarithmic integral along every sufficiently
interior ray of the ordered sheet. -/
theorem raw_original_axis_finite_sheet_separation_integral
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

    {β R ε κ:ℝ}(bp:0 < β)(b2:3*β < 2)(rp:0 < R)(ep:0 < ε)(kp:0 < κ):
    ∃(k:ℝ)(u:ℂ→ℝ)(Y:ℂ→E3),|k|=2*Real.pi ∧ Continuous Y ∧ (∀z,Y z∈A.leaf m) ∧
      (∀z:ℂ,0 < z.re → 0 < z.im/k →
        Y z=((normalReferencePlaneCoordinates flat.1 (Complex.exp z*(R:ℂ))):E3)+u z • m ∧
        0 < u (z+k • I) ∧ u (z+k • I) < u z ∧ u z < ε*Real.exp (β*(z.re+1)) ∧ ContDiffAt ℝ ∞ u z) ∧
      ∀x y:ℝ,2 < x → 2 < y/k → ∃B:ℝ,∀t:ℝ,0≤t →
        (∫s in (0:ℝ)..t,u ⟨x+s,y⟩-u ((⟨x+s,y⟩:ℂ)+k • I))≤B:=by
  obtain ⟨φ,Z,F,b,emb,ran,geo,an,rep,_,base,Q⟩:=raw_original_axis_ordered_quadrant_flux_with_radial_error
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad
  obtain ⟨D,dp,flux⟩:=raw_original_axis_global_linear_conjugate_flux_bound
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad
    Z F φ b emb ran geo an rep base
  obtain ⟨k,σ,u,Y,ak,sg,cY,mem,data⟩:=Q β R ε κ bp (by linarith) rp ep kp
  have kn:k≠0:=by intro h;rw [h,abs_zero] at ak;linarith [Real.pi_pos]
  refine ⟨k,u,Y,ak,cY,mem,?_,?_⟩
  · intro z a b
    obtain ⟨form,low,ord,bound,su,_⟩:=data z a b
    exact ⟨form,low,ord,bound,su⟩
  intro x y hx hy
  let E:=normalReferencePlaneCoordinates flat.1
  let M:=D*(Real.exp x*R+ε*Real.exp (β*(x+1)))
  have col(z:ℂ)(eq:z.re=x)(hy':2 < z.im/k):|(φ ∘ Y) z|≤M:=by
    obtain ⟨form,low,ord,ub,_⟩:=data z (by linarith) (by linarith)
    have normE:‖((E (Complex.exp z*(R:ℂ))):E3)‖=Real.exp x*R:=by
      change ‖E (Complex.exp z*(R:ℂ))‖=_
      rw [E.norm_map,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,eq]
    have normU:‖u z • m‖=u z:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (low.trans ord),flat.1,mul_one]
    have yn:‖Y z‖≤Real.exp x*R+ε*Real.exp (β*(x+1)):=by
      rw [form]
      exact (norm_add_le _ _).trans (by rw [normE,normU,←eq];linarith)
    exact (flux _ (mem z)).trans (mul_le_mul_of_nonneg_left yn dp.le)
  apply local_quadrant_separation_integral_of_flux u (φ ∘ Y) kn sg hx hy (C:=(κ*ε)^3*Real.exp (3*β)/R^2)
    (d:=2-3*β) (by positivity) (by linarith) col
  intro z a b
  obtain ⟨_,low,ord,_,su,sv,_,_,ex,ey⟩:=data z a b
  rw [show -(2-3*β)=3*β-2 by ring]
  exact ⟨su,sv,low,ord,ex,ey⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_finite_sheet_separation_integral
