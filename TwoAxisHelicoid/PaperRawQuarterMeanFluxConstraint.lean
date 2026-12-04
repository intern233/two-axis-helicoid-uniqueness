import TwoAxisHelicoid.PaperRawOrderedQuadrantFlux
import TwoAxisHelicoid.PaperQuarterMeanFluxConstraint

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace Interval

/-- For the ordered embedded logarithmic sheet of the original-axis
positive leaf, the actual axis-normalized conjugate flux obeys the
quarter-circle integral estimate for all radii and the large-radius
one-sided bound at every translated quadrant vertex. -/
theorem raw_original_axis_positive_quarter_mean_flux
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
      ∀(β R ε κ:ℝ),0<β→3*β<2→0<R→0<ε→0<κ→
      ∃(k τ σ:ℝ)(u:ℂ→ℝ)(Y:ℂ→E3),|k|=2*Real.pi ∧ |τ|=1 ∧ 0<τ/k ∧ (σ=1 ∨ σ= -1) ∧
        Continuous Y ∧ (∀z,Y z∈A.leaf m) ∧
        (∀z:ℂ,0<z.re→0<z.im/k→Y z=((normalReferencePlaneCoordinates flat.1 (Complex.exp z*(R:ℂ))):E3)+u z • m ∧
          0<u (z+(k:ℂ)*I) ∧ u (z+(k:ℂ)*I)<u z ∧ u z<ε*Real.exp (β*(z.re+1))) ∧
        ∀x y:ℝ,0<x→0<y/k→
        let V:=φ ∘ Y
        let H(r:ℝ):=∫t in (0:ℝ)..Real.pi/2,u (logFluxQuarterCircle x y τ r t)
        let B:=(κ*ε)^3*Real.exp (3*β)/R^2*Real.pi/(2-3*β)
        (∀r:ℝ,0<r→0≤H r ∧ DifferentiableAt ℝ H r ∧
          |r*deriv H r-(σ*τ)*(V ⟨x,y+τ*r⟩-V ⟨x+r,y⟩)|≤B) ∧
        ∀δ:ℝ,0<δ→∀T:ℝ,∃r:ℝ,T<r ∧ 0<r ∧ -B-δ<(σ*τ)*(V ⟨x,y+τ*r⟩-V ⟨x+r,y⟩):=by
  obtain ⟨φ,Z,F,b,emb,ran,geo,an,rep,cφ,base,Q⟩:=raw_original_axis_ordered_quadrant_flux_with_radial_error
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad
  refine ⟨φ,Z,F,b,emb,ran,geo,an,rep,cφ,base,?_⟩
  intro β R ε κ bp b2 rp ep kp
  obtain ⟨k,σ,u,Y,ak,sg,cY,mem,data⟩:=Q β R ε κ bp (by linarith) rp ep kp
  have kn:k≠0:=by intro hz;rw [hz,abs_zero] at ak;linarith [Real.pi_pos]
  let τ:ℝ:=if 0<k then 1 else -1
  have tn:|τ|=1:=by dsimp [τ];split <;> norm_num
  have tk:0<τ/k:=by
    dsimp [τ]
    split_ifs with pos
    · exact div_pos zero_lt_one pos
    · exact div_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne (le_of_not_gt pos) kn)
  refine ⟨k,τ,σ,u,Y,ak,tn,tk,sg,cY,mem,?_,?_⟩
  · intro z xp yp
    obtain ⟨form,low,ord,bd,_⟩:=data z xp yp
    exact ⟨form,low,ord,bd⟩
  intro x y xp yp
  apply positive_quarter_circle_flux_constraint u (φ ∘ Y) xp.le (by positivity) (by linarith) tn
  intro r hr t ht
  let z:=logFluxQuarterCircle x y τ r t
  have re:z.re=x+r*Real.cos t:=by simp [z,logFluxQuarterCircle,-Complex.ofReal_cos,-Complex.ofReal_sin]
  have im:z.im=y+τ*r*Real.sin t:=by simp [z,logFluxQuarterCircle,-Complex.ofReal_cos,-Complex.ofReal_sin]
  have cos₀:=Real.cos_nonneg_of_mem_Icc (show t∈Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩)
  have sin₀:=Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
  have zx:0<z.re:=re ▸ add_pos_of_pos_of_nonneg xp (mul_nonneg hr.le cos₀)
  have zy:0<z.im/k:=by
    rw [im,add_div,show τ*r*Real.sin t/k=(τ/k)*r*Real.sin t by ring]
    exact add_pos_of_pos_of_nonneg yp (mul_nonneg (mul_nonneg tk.le hr.le) sin₀)
  obtain ⟨_,low,ord,_,su,sv,_,_,ex,ey⟩:=data z zx zy
  have expeq:(3*β-2)*z.re= -(2-3*β)*(x+r*Real.cos t):=by rw [re];ring
  exact ⟨low.trans ord,su,sv,expeq ▸ ex,expeq ▸ ey⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_positive_quarter_mean_flux
