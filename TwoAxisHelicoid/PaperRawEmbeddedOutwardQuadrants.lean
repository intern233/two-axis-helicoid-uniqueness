import TwoAxisHelicoid.PaperRawNormalAxisOutwardSheets
import TwoAxisHelicoid.PaperExactNormalProjectionCoordinate
import TwoAxisHelicoid.PaperQuadrantLogEmbedding
import TwoAxisHelicoid.PaperContinuousInfiniteSpiral
import TwoAxisHelicoid.PaperRawNormalAxisInfiniteSpirals

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

set_option maxHeartbeats 800000 in
/-- The actual one-sided original-axis leaf contains a continuously
embedded infinite-sheeted quadrant over all radii above R. The
unwrapped angle runs without bound, the physical radius and angle
are exact, and successive sheets approach the support plane uniformly
on each bounded interval of log radii. -/
theorem raw_normal_original_axis_embedded_sublinear_outward_quadrants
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
    {β R ε:ℝ}(bp:0<β)(b1:β<1)(rp:0<R)(ep:0<ε):
    ∃(P:E3→L[ℝ]ℂ)(k:ℝ)(Q:C(Ici (0:ℝ)×Ici (0:ℝ),E3)),
      (∀v,‖P v‖≤‖v‖) ∧ (∀v,‖v‖≤‖P v‖+|inner ℝ v m|) ∧
      (∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧ (∀z:ℂ,P ((normalReferencePlaneCoordinates flat.1 z):E3)=z) ∧
      |k|=2*Real.pi ∧ Topology.IsEmbedding Q ∧
      (∀z:Ici (0:ℝ)×Ici (0:ℝ),Q z∈A.leaf m ∧
        P (Q z)=Complex.exp (((z.1:ℝ):ℂ)+((k*(z.2:ℝ):ℝ):ℂ)*I)*(R:ℂ) ∧
        0 < inner ℝ (Q z) m ∧ inner ℝ (Q z) m<ε*Real.exp (β*((z.1:ℝ)+1))) ∧
      ∀T e:ℝ,0<e→∃N:ℕ,∀z:Ici (0:ℝ)×Ici (0:ℝ),(z.1:ℝ)≤T→(N:ℝ)≤z.2→inner ℝ (Q z) m<e:=by
  let E:=normalReferencePlaneCoordinates flat.1
  obtain ⟨P,np,split,ker,pcoord⟩:=complex_projection_normal_plane_coordinate_estimates m flat.1
  have pm:P m=0:=(ker m).2 ⟨1,one_smul _ _⟩
  have hJ(z:ℂ):inner ℝ (E z:E3) m=0:=(normalReferencePlane_mem m _).mp (E z).property
  obtain ⟨θ,θp,G,_,ge⟩:=raw_normal_original_axis_global_outward_logarithmic_sheets s horizontal vertical finer shrinks A
    iso blowup regular hits outside N nc unit orth m axis flat cp quad P np split ker bp b1
  let η:=min ε (θ*R)
  obtain ⟨b,F,fs,_,fv,flim⟩:=raw_normal_original_axis_infinite_spirals_with_uniform_zero_limit s horizontal vertical
    finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat R rp η (lt_min ep (mul_pos θp rp))
  obtain ⟨H,hs,hb,lim⟩:=continuous_height_of_infinite_spiral F fs (fun n t=>⟨(fv n t).1,(fv n t).2.1⟩) flim
  let k:=2*Real.pi*traversalDegree b
  have ak:|k|=2*Real.pi:=by cases b <;> simp [k,traversalDegree,abs_of_pos Real.pi_pos]
  have kn:k≠0:=by intro n;rw [n,abs_zero] at ak;nlinarith [Real.pi_pos]
  let B:=Ici (0:ℝ)
  let phase(t:B):ℂ:=Complex.exp (((k*(t:ℝ):ℝ):ℂ)*I)
  have cph:Continuous phase:=by dsimp only [phase];fun_prop
  have nph(t:B):‖phase t‖=1:=by simp [phase,Complex.norm_exp]
  let Y(t:B):E3:=(E (R • phase t):E3)+H t • m
  have cy:Continuous Y:=by
    have cj:Continuous (fun z:ℂ=>(E z:E3)):=continuous_subtype_val.comp E.continuous
    have cr:Continuous (fun t:B=>R • phase t):=cph.const_smul R
    have cm:Continuous (fun t:B=>H t • m):=H.continuous.smul (continuous_const:Continuous (fun _:B=>m))
    exact (cj.comp cr).add cm
  have yh(t:B):inner ℝ (Y t) m=H t:=by simp only [Y,inner_add_left,hJ,real_inner_smul_left,real_inner_self_eq_norm_sq,
    flat.1,one_pow,mul_one,zero_add]
  have py(t:B):P (Y t)=R • phase t:=by
    change P ((E (R • phase t):E3)+H t • m)=_
    rw [map_add,map_smul P (H t) m,pm,smul_zero,add_zero,pcoord]
  have ry(t:B):‖P (Y t)‖=R:=by rw [py,norm_smul,nph,Real.norm_eq_abs,abs_of_pos rp,mul_one]
  have leaf(t:B):Y t∈A.leaf m:=by
    let n:=⌊(t:ℝ)⌋₊
    have lo:(n:ℝ)≤(t:ℝ):=Nat.floor_le t.2
    have hi:(t:ℝ)<(n:ℝ)+1:=Nat.lt_floor_add_one _
    let v:unitInterval:=⟨(t:ℝ)-n,sub_nonneg.mpr lo,by linarith⟩
    have te:t=⟨(n:ℝ)+(v:ℝ),add_nonneg n.cast_nonneg v.2.1⟩:=Subtype.ext (by dsimp [v];ring)
    have tt:(t:ℝ)=(n:ℝ)+(v:ℝ):=congrArg Subtype.val te
    have ang:orientationRay (((chooseTraversal b v:unitInterval):ℝ):OrientationCircle)=phase t:=by
      change _=Complex.exp (((2*Real.pi*traversalDegree b*(t:ℝ):ℝ):ℂ)*I)
      rw [tt,mul_assoc (2*Real.pi)]
      exact angular_traversal_unwrapped_exp b n v
    have hh:H t=F n v:=(congrArg H te).trans (hs n v)
    change (E (R • phase t):E3)+H t • m∈_
    rw [←ang,hh];exact (fv n v).2.2
  let V:={v:E3|v∈A.leaf m ∧ inner ℝ v m<θ*‖P v‖}
  let j(t:B):V:=⟨Y t,leaf t,by rw [yh,ry];exact (hb t).2.trans_le (min_le_right _ _)⟩
  have cj:Continuous j:=cy.subtype_mk _
  let Q:C(B×B,E3):=⟨fun z=>G (z.1,j z.2),G.continuous.comp (continuous_fst.prodMk (cj.comp continuous_snd))⟩
  have ql(z:B×B):Q z∈A.leaf m:=(ge z.1 (j z.2)).1
  have project(z:B×B):P (Q z)=Complex.exp (((z.1:ℝ):ℂ)+((k*(z.2:ℝ):ℝ):ℂ)*I)*(R:ℂ):=by
    change P (G (z.1,j z.2))=_
    rw [(ge z.1 (j z.2)).2.1]
    change Complex.exp ((z.1:ℝ):ℂ)*P (Y z.2)=_
    rw [py,Complex.exp_add,Complex.real_smul]
    dsimp only [phase];ring
  have hbnd(z:B×B):inner ℝ (Q z) m≤Real.exp (β*((z.1:ℝ)+1))*H z.2:=by
    have h:=(ge z.1 (j z.2)).2.2
    change inner ℝ (Q z) m≤_*inner ℝ (Y z.2) m at h
    rwa [yh] at h
  obtain ⟨X,emb,ran,_,axisX⟩:=raw_normal_original_axis_global_plane_coordinates s horizontal vertical finer
    shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  rw [raw_isolated_normal_original_axis_has_exactly_one_positive_leaf s horizontal vertical finer shrinks A iso
    blowup regular hits outside N nc unit orth m axis flat] at ran
  obtain ⟨J,cJ,exJ⟩:=cut_leaf_projection_has_complex_logarithm X emb m axisX P P.continuous ker
  rw [ran] at cJ exJ
  have nz(z:B×B):P (Q z)≠0:=project z ▸ mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr rp.ne')
  have qe:=projected_log_quadrant_is_embedded (U:={v:E3|v∈A.leaf m ∧ P v≠0}) Q (fun z=>⟨ql z,nz z⟩) J cJ P (fun v hv=>exJ v hv.1 hv.2) kn project
  obtain ⟨_,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  refine ⟨P,k,Q,np,split,ker,pcoord,ak,qe.1,fun z=>⟨ql z,project z,(side _ (ql z)).1,?_⟩,?_⟩
  · exact (hbnd z).trans_lt (by rw [mul_comm ε];exact mul_lt_mul_of_pos_left ((hb z.2).2.trans_le (min_le_left _ _)) (Real.exp_pos _))
  · intro T e ep
    let C:=Real.exp (β*(T+1))
    have cp:0<C:=Real.exp_pos _
    obtain ⟨N,nr⟩:=lim (e/C) (div_pos ep cp)
    refine ⟨N,?_⟩
    intro z zt zn
    have upper:Real.exp (β*((z.1:ℝ)+1))≤C:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) bp.le)
    exact (hbnd z).trans_lt ((mul_le_mul_of_nonneg_right upper (hb z.2).1.le).trans_lt
      ((lt_div_iff₀' cp).mp (nr z.2 zn)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_normal_original_axis_embedded_sublinear_outward_quadrants
