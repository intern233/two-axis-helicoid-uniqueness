import TwoAxisHelicoid.PaperPhysicalDiskTangentSpeed
import TwoAxisHelicoid.PaperUniformLowOutwardTilt
import TwoAxisHelicoid.PaperPositiveRadialCurveFlux
import TwoAxisHelicoid.PaperRawAxisNormalizedFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- From every sufficiently low point of the actual positive leaf,
the normalized physical conjugate flux on its entire outward lift
changes by at most twice the increase in the projected radius. -/
theorem raw_original_axis_outward_cone_flux_control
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
    (ker:∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)):
    ∃(φ:E3→ℝ)(Z:ℂ→E3)(F:ℂ→ℂ)(b:ℝ),Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)) ∧
      range (fun w:complexUnitDisk=>Z (w:ℂ))=A.leaf m ∧ AnalyticOnNhd ℂ F complexUnitDisk ∧
      (∀z∈complexUnitDisk,(F z).re=inner ℝ (Z z) m ∧ (F z).im=φ (Z z)+b) ∧
      ContinuousOn φ (A.leaf m) ∧ (∀r:ℝ,0<r→φ (r • m)=0) ∧ ∃θ:ℝ,0<θ ∧
      ∀y∈A.leaf m,inner ℝ y m<θ*‖P y‖→∃γ:ℝ→E3,Continuous γ ∧ γ 0=y ∧ (∀t,γ t∈A.leaf m) ∧
        ∀t:ℝ,0≤t→P (γ t)=Real.exp t • P y ∧
        inner ℝ (γ t) m≤Real.exp ((1/2:ℝ)*(t+1))*inner ℝ y m ∧
        |φ (γ t)-φ y|≤2*(‖P (γ t)‖-‖P y‖):=by
  obtain ⟨φ,Z,F,b,emb,ran,geo,an,rep,cφ,base,law⟩:=raw_normal_original_axis_global_axis_normalized_flux
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  obtain ⟨reg,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  obtain ⟨θ₀,p₀,G,g0,out⟩:=raw_normal_original_axis_global_outward_logarithmic_sheets
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad
    P np split ker (β:=1/2) (by norm_num) (by norm_num)
  obtain ⟨ξ,ξp,tilt⟩:=raw_normal_original_axis_log_height_slope_tends_to_zero
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad (ε:=1) zero_lt_one
  let δ:=min ξ (1/2:ℝ)
  have pd:0<δ:=lt_min ξp (by norm_num)
  let θ:=min θ₀ (δ/Real.exp 1)
  refine ⟨φ,Z,F,b,emb,ran,an,rep,cφ,base,θ,lt_min p₀ (div_pos pd (Real.exp_pos _)),?_⟩
  intro y hy low
  let y₀:{v:E3|v∈A.leaf m ∧ inner ℝ v m<θ₀*‖P v‖}:=⟨y,hy,low.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))⟩
  let time₀ (t:ℝ):Ici (0:ℝ):=⟨max t 0,show (0:ℝ) ≤ max t 0 from le_max_right _ _⟩
  let γ(t:ℝ):=G (time₀ t,y₀)
  have cT:Continuous time₀:=(continuous_id.max continuous_const).subtype_mk _
  have cg:Continuous γ:=G.continuous.comp (cT.prodMk continuous_const)
  have start:γ 0=y:=by simpa only [γ,time₀,le_refl,max_eq_right] using g0 y₀
  have mem(t:ℝ):γ t∈A.leaf m:=(out (time₀ t) y₀).1
  have spec(t:ℝ)(ht:0≤t):P (γ t)=Real.exp t • P y ∧
      inner ℝ (γ t) m≤Real.exp ((1/2:ℝ)*(t+1))*inner ℝ y m:=by
    obtain ⟨_,spec,h⟩:=out (time₀ t) y₀
    constructor
    · simpa only [γ,time₀,max_eq_left ht,←Complex.ofReal_exp,Complex.real_smul] using spec
    · simpa only [γ,time₀,max_eq_left ht] using h
  have lowstart:inner ℝ y m<(δ/Real.exp 1)*‖P y‖:=low.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have bound(t:ℝ)(pt:0<t)(z:ℂ)(hz:z∈complexUnitDisk)(eq:Z z=γ t)(v:ℂ):
      ‖fderiv ℝ Z z v‖≤2*‖P (fderiv ℝ Z z v)‖:=by
    apply harmonic_leaf_disk_projected_speed finer A regular reg Z m P split (fun w hw=>ran ▸ mem_range_self (⟨w,hw⟩:complexUnitDisk)) (fun w hw=>(geo w hw).1) hz _ v
    intro u hu
    have path:=spec t pt.le
    have sm:=sublinear_outward_path_stays_in_low_cone (side y hy).1.le pt.le lowstart path.2
    have pn:‖P (γ t)‖=Real.exp t*‖P y‖:=by rw [path.1,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hb:inner ℝ (γ t) m<δ*‖γ t‖:=(pn ▸ sm).trans_le (mul_le_mul_of_nonneg_left (np _) pd.le)
    have sl:=tilt (γ t) (mem t) (hb.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))) u (eq ▸ hu)
    have small:=hb.trans_le (mul_le_mul_of_nonneg_right (min_le_right ξ (1/2:ℝ)) (norm_nonneg _))
    have nz:γ t≠0:=by intro e;have p:=(side _ (mem t)).1;rw [e,inner_zero_left] at p;exact (lt_irrefl _ p)
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr nz)
    rw [one_mul] at sl
    nlinarith [mul_le_mul_of_nonneg_right small.le (norm_nonneg (coordinateToEuclidean u))]
  refine ⟨γ,cg,start,mem,fun t ht=>⟨(spec t ht).1,(spec t ht).2,?_⟩⟩
  have f:=positive_radial_curve_flux_increment Z γ P φ emb (fun z hz=>⟨(geo z hz).1,(geo z hz).2.2⟩)
    cg (fun t=>ran ▸ mem t) (ran ▸ cφ) (fun t sm=>⟨(law γ cg mem t sm).1,(law γ cg mem t sm).2.1⟩)
    (P y) (fun t ht=>(spec t ht).1) 2 bound ht
  simpa only [start] using f
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_outward_cone_flux_control
