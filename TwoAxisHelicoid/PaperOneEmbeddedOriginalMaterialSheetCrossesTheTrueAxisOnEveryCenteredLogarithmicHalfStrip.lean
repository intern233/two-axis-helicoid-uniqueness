import TwoAxisHelicoid.PaperAllRealAngularWindowsOfTheTrueTransverseAxisAreCompatibleAndHaveStrictHalfTurnOrder
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- In the complex log plane every closed half strip is convex. -/
theorem the_centered_logarithmic_half_strip_is_path_connected (L A:ℝ)(ha:0≤A):
    IsPathConnected {z:ℂ|L≤z.re ∧ |z.im|≤A}:=by
  apply Convex.isPathConnected
  · intro x hx y hy a b hA hB ab
    obtain ⟨xr,xi⟩:=hx
    obtain ⟨yr,yi⟩:=hy
    rcases abs_le.mp xi with ⟨xlo,xhi⟩
    rcases abs_le.mp yi with ⟨ylo,yhi⟩
    change L≤(a • x+b • y).re ∧ |(a • x+b • y).im|≤A
    simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left xr hA,mul_le_mul_of_nonneg_left yr hB,congrArg (fun t:ℝ=>t*L) ab]
    · apply abs_le.mpr
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left xlo hA,mul_le_mul_of_nonneg_left ylo hB,congrArg (fun t:ℝ=>t*A) ab]
      · nlinarith only [mul_le_mul_of_nonneg_left xhi hA,mul_le_mul_of_nonneg_left yhi hB,congrArg (fun t:ℝ=>t*A) ab]
  · exact ⟨(L:ℂ),by simpa using And.intro (le_refl L) ha⟩

/-- Gluing the real positive and negative angular windows on the
material surface gives a single globally injective embedding parameter
in logarithmic coordinates, centered at the true physical ray. -/
theorem one_embedded_original_material_sheet_on_every_centered_logarithmic_half_strip
    (s:PaperSurface)(N:s.carrier→E3){m u:E3}(mn:m≠0)(line:∀t:ℝ,t • m∈s.image)
    (P:E3→L[ℝ]ℂ)(ker:∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m))
    {A:ℝ}(ap:0<A)(lo:TrueTransverseRayAngularWindow s N m u P (-A))(hi:TrueTransverseRayAngularWindow s N m u P A):
    let X:=coordinateToEuclidean ∘ s.position
    ∃L:ℝ,let D: Set ℂ:={z:ℂ|L≤z.re ∧ |z.im|≤A}
      ∃G:C(D,s.carrier),Injective G ∧ (∀z:D,P (X (G z))=Complex.exp z) ∧
        (∀z:D,(z:ℂ).im=0→X (G z)=Real.exp (z:ℂ).re • u) ∧
        (∀z:D,inner ℝ m (N (G z))≠0) ∧
        (∀ε>0,∃R:ℝ,∀z:D,R≤Real.exp (z:ℂ).re→|inner ℝ m (X (G z))|≤ε*Real.exp (z:ℂ).re) ∧
        ∀z:D,(z:ℂ).im≠0→(Complex.exp (((z:ℂ).im:ℂ)*Complex.I)).im=0→inner ℝ m (X (G z))≠0:=by
  intro X
  obtain ⟨K,ck,win⟩:=true_end_transverse_exponential_sections_over_arbitrary_connected_log_windows_are_injective s m mn line P P.continuous ker
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  obtain ⟨b,kb⟩:=(ck.image (P.continuous.comp cx)).isBounded.subset_closedBall (0:ℂ)
  let B:=max (max lo.radius hi.radius) b+1
  have bLo:lo.radius≤B:=by dsimp [B];linarith only [le_max_left lo.radius hi.radius,le_max_left (max lo.radius hi.radius) b]
  have bHi:hi.radius≤B:=by dsimp [B];linarith only [le_max_right lo.radius hi.radius,le_max_left (max lo.radius hi.radius) b]
  have bb:b<B:=by dsimp [B];linarith only [le_max_right (max lo.radius hi.radius) b]
  have bp:0<B:=lo.positive.trans_le bLo
  refine ⟨Real.log B,?_⟩
  intro D
  let R:=fun z:D=>Real.exp (z:ℂ).re
  let θ:=fun z:D=>(z:ℂ).im
  have rc:Continuous R:=Real.continuous_exp.comp (Complex.continuous_re.comp continuous_subtype_val)
  have tc:Continuous θ:=Complex.continuous_im.comp continuous_subtype_val
  have large(z:D):B≤R z:=by rw [←Real.exp_log bp];exact Real.exp_le_exp.mpr z.2.1
  let rl:D→Ici lo.radius:=fun z=>⟨R z,bLo.trans (large z)⟩
  let rh:D→Ici hi.radius:=fun z=>⟨R z,bHi.trans (large z)⟩
  let al:D→unitInterval:=fun z=>⟨max (-(θ z)/A) 0,le_max_right _ _,max_le (by
    apply (div_le_iff₀ ap).mpr
    have h: -A≤θ z:=(abs_le.mp z.2.2).1
    linarith) zero_le_one⟩
  let ah:D→unitInterval:=fun z=>⟨max ((θ z)/A) 0,le_max_right _ _,max_le (by
    apply (div_le_iff₀ ap).mpr
    have h:θ z≤A:=(abs_le.mp z.2.2).2
    linarith) zero_le_one⟩
  have alc:Continuous al:=((tc.neg.div_const A).max continuous_const).subtype_mk _
  have ahc:Continuous ah:=((tc.div_const A).max continuous_const).subtype_mk _
  let l:=fun z:D=>lo.graph (al z,rl z)
  let h:=fun z:D=>hi.graph (ah z,rh z)
  have lc:Continuous l:=lo.graph.continuous.comp (alc.prodMk (rc.subtype_mk _))
  have hc:Continuous h:=hi.graph.continuous.comp (ahc.prodMk (rc.subtype_mk _))
  have l0(z:D)(eq:θ z=0):al z=0:=Subtype.ext (by simp [al,eq])
  have h0(z:D)(eq:θ z=0):ah z=0:=Subtype.ext (by simp [ah,eq])
  have xLo(z:D)(eq:θ z=0):X (l z)=R z • u:=by change coordinateToEuclidean (s.position (lo.graph (al z,rl z)))=_;rw [l0 z eq,lo.seed]
  have xHi(z:D)(eq:θ z=0):X (h z)=R z • u:=by change coordinateToEuclidean (s.position (hi.graph (ah z,rh z)))=_;rw [h0 z eq,hi.seed]
  have emb:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let G:C(D,s.carrier):=⟨fun z=>if θ z≤0 then l z else h z,lc.if_le hc tc continuous_const (fun z eq=>emb.injective ((xLo z eq).trans (xHi z eq).symm))⟩
  have angLo(z:D)(neg:θ z≤0):(-A)*(al z:ℝ)=θ z:=by
    change (-A)*max (-(θ z)/A) 0=θ z
    rw [max_eq_left (div_nonneg (neg_nonneg.mpr neg) ap.le)]
    field_simp
  have angHi(z:D)(pos:0≤θ z):A*(ah z:ℝ)=θ z:=by
    change A*max (θ z/A) 0=θ z
    rw [max_eq_left (div_nonneg pos ap.le)]
    field_simp
  have proj(z:D):P (X (G z))=Complex.exp z:=by
    have split:(R z:ℂ)*Complex.exp ((θ z:ℂ)*Complex.I)=Complex.exp z:=by
      rw [Complex.ofReal_exp,←Complex.exp_add,Complex.re_add_im]
    by_cases side:θ z≤0
    · change P (X (if θ z≤0 then l z else h z))=_
      rw [ite_eq_left side]
      change P (coordinateToEuclidean (s.position (lo.graph (al z,rl z))))=_
      rw [lo.projection,angLo z side];exact split
    · change P (X (if θ z≤0 then l z else h z))=_
      rw [ite_eq_right side]
      change P (coordinateToEuclidean (s.position (hi.graph (ah z,rh z))))=_
      rw [hi.projection,angHi z (le_of_not_ge side)];exact split
  have off(z:D):G z∉K:=by
    intro inside
    have bound:=mem_closedBall_zero_iff.mp (kb (mem_image_of_mem (P ∘ X) inside))
    change ‖P (X (G z))‖≤b at bound
    rw [proj,Complex.norm_exp] at bound
    exact ((bb.trans_le (large z)).not_ge bound)
  have ig:Injective G:=(win D (the_centered_logarithmic_half_strip_is_path_connected _ A ap.le) G 1 one_ne_zero off (fun z=>by simpa only [mul_one] using proj z)).1
  refine ⟨G,ig,proj,?_,?_,?_,?_⟩
  · intro z eq
    change X (if θ z≤0 then l z else h z)=_
    rw [ite_eq_left (le_of_eq eq)];exact xLo z eq
  · intro z
    change inner ℝ m (N (if θ z≤0 then l z else h z))≠0
    split_ifs
    · exact lo.transverse _ _
    · exact hi.transverse _ _
  · intro ε ep
    obtain ⟨R1,p1⟩:=lo.small ε ep
    obtain ⟨R2,p2⟩:=hi.small ε ep
    refine ⟨max R1 R2,?_⟩
    intro z big
    change |inner ℝ m (X (if θ z≤0 then l z else h z))|≤_
    split_ifs
    · exact p1 (rl z) ((le_max_left _ _).trans big) _
    · exact p2 (rh z) ((le_max_right _ _).trans big) _
  · intro z tn im
    change inner ℝ m (X (if θ z≤0 then l z else h z))≠0
    split_ifs with side
    · obtain ⟨_,an⟩:=mul_ne_zero_iff.mp (show (-A)*(al z:ℝ)≠0 by rwa [angLo z side])
      exact lo.nonzero (al z) an (by rw [angLo z side];exact im) (rl z)
    · obtain ⟨_,an⟩:=mul_ne_zero_iff.mp (show A*(ah z:ℝ)≠0 by rwa [angHi z (le_of_not_ge side)])
      exact hi.nonzero (ah z) an (by rw [angHi z (le_of_not_ge side)];exact im) (rh z)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_centered_logarithmic_half_strip_is_path_connected
#print axioms TwoAxisHelicoid.Paper.one_embedded_original_material_sheet_on_every_centered_logarithmic_half_strip

