import TwoAxisHelicoid.PaperEveryCompactFamilyOfPathsInARegularFlatBlowdownPlaneHasJointlyContinuousGenuineMaterialLiftsFromAllItsSmallInitialSections
import TwoAxisHelicoid.PaperAContinuousMaterialSectionOnAClosedCentralDiskAndACompatibleAnnulusGlueToOneTransverseSectionOfTheWholeLargerDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace unitInterval

/-- Extend the original section over an arbitrary compact radial domain avoiding the singularities away from zero. The height on the whole output obeys the chosen bound. -/
theorem a_low_transverse_material_disk_extends_to_every_compact_radially_star_shaped_regular_central_region_with_arbitrarily_small_height
    (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V→
      surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0)
    {r ε:ℝ}(rp:0<r)(ep:0<ε){H:Set ℂ}(compact:IsCompact H)
    (radial:∀z∈H,∀u∈Icc (0:ℝ) 1,u • z∈H)
    (clear:∀z∈H,z≠0 → concentrationPlaneInclusion flat.1 z∉S):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (p:s.carrier)=>a i • X p
    let P:=concentrationPlaneProjection flat.1
    let J:=concentrationPlaneInclusion flat.1
    ∃d>0,∀ᶠ i in (l:Filter ℕ),∀f:ℂ→s.carrier,ContinuousOn f {z|‖z‖≤r}→
      (∀z:ℂ,‖z‖≤r→P (Z i (f z))=z ∧ inner ℝ m (ν (X (f z)))≠0 ∧ |inner ℝ (Z i (f z)) m|<ε)→
      (∀z:ℂ,‖z‖=r→∃b:ℝ,|b|<d ∧ Z i (f z)=J z+b • m)→
      ∃F:ℂ→s.carrier,ContinuousOn F ({z|‖z‖≤r} ∪ H) ∧ (∀z:ℂ,‖z‖≤r→F z=f z) ∧
      ∀z∈({z|‖z‖≤r} ∪ H),P (Z i (F z))=z ∧ inner ℝ m (ν (X (F z)))≠0 ∧ |inner ℝ (Z i (F z)) m|<ε:=by
  classical
  intro X Z P J
  let K:={z:ℂ|r≤‖z‖} ∩ H
  have ck:IsCompact K:=compact.inter_left (isClosed_le continuous_const continuous_norm)
  let _ :CompactSpace K:=isCompact_iff_compactSpace.mp ck
  let u:=fun z:K=>(r/‖(z:ℂ)‖) • (z:ℂ)
  have zp(z:K):0<‖(z:ℂ)‖:=rp.trans_le z.property.1
  have ur(z:K):‖u z‖=r:=by
    dsimp only [u]
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg rp.le (zp z).le),div_mul_cancel₀ _ (zp z).ne']
  have cu:Continuous u:=(continuous_const.div continuous_subtype_val.norm (fun z=>(zp z).ne')).smul continuous_subtype_val
  let w:=fun v:unitInterval×K=>(1-(v.1:ℝ)) • u v.2 + (v.1:ℝ) • (v.2:ℂ)
  have cw:Continuous w:=((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (cu.comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))
  have w0(z:K):w (0,z)=u z:=by simp [w]
  have w1(z:K):w (1,z)=(z:ℂ):=by simp [w]
  have wp(t:unitInterval)(z:K):w (t,z)≠0:=by
    have id:w (t,z)=((1-(t:ℝ))*(r/‖(z:ℂ)‖)+(t:ℝ)) • (z:ℂ):=by dsimp only [w,u];rw [smul_smul,add_smul]
    have coef:0<(1-(t:ℝ))*(r/‖(z:ℂ)‖)+(t:ℝ):=by
      rcases eq_or_lt_of_le t.property.1 with t0|tp
      · rw [←t0];simp [div_pos rp (zp z)]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg rp.le (zp z).le)) tp
    rw [id,smul_ne_zero_iff]
    exact ⟨coef.ne',norm_ne_zero_iff.mp (zp z).ne'⟩
  have valid(t:unitInterval)(z:K):w (t,z)∈H:=by
    have num:0≤r/‖(z:ℂ)‖:=div_nonneg rp.le (zp z).le
    have den:r/‖(z:ℂ)‖≤1:=(div_le_one (zp z)).mpr z.property.1
    change (1-(t:ℝ)) • ((r/‖(z:ℂ)‖) • (z:ℂ)) + (t:ℝ) • (z:ℂ)∈H
    rw [smul_smul,←add_smul]
    exact radial _ z.property.2 _ ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) num) t.property.1,
      by nlinarith only [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr den)]⟩
  let β:C(unitInterval×K,E3):=⟨J ∘ w,J.continuous.comp cw⟩
  have incl(z:ℂ):inner ℝ (J z) m=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates flat.1 z).property
  have pj(z:ℂ):P (J z)=z:=(concentrationPlaneProjection_properties flat.1).1 z
  have pn:P m=0:=(concentrationPlaneProjection_properties flat.1).2.1
  have plane(t:unitInterval)(z:K):inner ℝ (β (t,z)) m=0 ∧ β (t,z)∉S:=by
    exact ⟨incl _,clear _ (valid t z) (wp t z)⟩
  obtain ⟨d,dp,paths⟩:=a_compact_family_of_paths_in_a_regular_flat_blowdown_plane_lifts_jointly_from_every_continuous_family_of_sufficiently_low_original_seeds
    s normal finer A regular hits outside flat β plane ε ep
  refine ⟨d,dp,?_⟩
  filter_upwards [paths] with i lift
  intro f cf core edge
  let base:C(K,s.carrier):=⟨f ∘ u,cf.comp_continuous cu (fun z=>(ur z).le)⟩
  choose h sh pos using fun z:K=>edge (u z) (ur z)
  obtain ⟨G,start,law⟩:=lift base h (fun z=>⟨sh z,by change Z i (f (u z))=J (w (0,z))+h z • m;rw [w0,pos]⟩)
  let g:C(K,s.carrier):=⟨fun z=>G (1,z),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let Q:=fun (z:ℂ)(p:s.carrier)=>P (Z i p)=z ∧ inner ℝ m (ν (X p))≠0 ∧ |inner ℝ (Z i p) m|<ε
  have coord(t:unitInterval)(z:K):P (Z i (G (t,z)))=w (t,z):=by
    obtain ⟨b,_,eq⟩:=(law t z).2
    change Z i (G (t,z))=J (w (t,z))+b • m at eq
    rw [eq,map_add,map_smul,pn,smul_zero,add_zero]
    exact pj _
  have outer(z:K):Q z (g z):=by
    obtain ⟨h,low,equ⟩:=(law 1 z).2
    refine ⟨(coord 1 z).trans (w1 z),(law 1 z).1,?_⟩
    change Z i (g z)=J (w (1,z))+h • m at equ
    rw [equ,inner_add_left,incl,zero_add,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one]
    exact low
  have agree(z:K)(eq:‖(z:ℂ)‖=r):g z=f z:=by
    have uz:u z=(z:ℂ):=by dsimp only [u];rw [eq,div_self rp.ne',one_smul]
    have constant(t:unitInterval):w (t,z)=(z:ℂ):=by
      dsimp only [w]
      rw [uz,←add_smul,sub_add_cancel,one_smul]
    obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
    let N:=ν ∘ X
    obtain ⟨_,loc⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s N nc unit orth flat.1
    let γ:C(unitInterval,s.carrier):=⟨fun t=>G (t,z),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let γ₀:=ContinuousMap.const unitInterval (f z)
    have eqP(t:unitInterval):(P ∘ X) (γ t)=(P ∘ X) (γ₀ t):=by
      have e:(a i) • P (X (γ t))=(a i) • P (X (f z)):=by
        rw [←map_smul,←map_smul]
        exact ((coord t z).trans (constant t)).trans (core z eq.le).1.symm
      exact (smul_right_injective _ (A.positive i).ne') e
    apply one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space (P ∘ X) loc γ γ₀ (fun t=>(law t z).1) eqP 0 _ 1
    change G (0,z)=f z
    rw [start]
    exact congrArg f uz
  let F:=fun z:ℂ=>if hz:z∈K then g ⟨z,hz⟩ else f z
  have keep(z:ℂ)(hz:‖z‖≤r):F z=f z:=by
    dsimp only [F]
    split_ifs with hk
    · exact agree ⟨z,hk⟩ (hz.antisymm hk.1)
    · rfl
  have innerC:ContinuousOn F {z|‖z‖≤r}:=cf.congr fun z hz=>keep z hz
  have outerC:ContinuousOn F K:=continuousOn_iff_continuous_domRestrict.mpr (g.continuous.congr (fun z=>by change g z=F z;dsimp only [F];rw [dite_eq_left z.property]))
  have fits:({z:ℂ|‖z‖≤r} ∪ H)⊆{z|‖z‖≤r} ∪ K:=by
    rintro z (hz|hz)
    · exact Or.inl hz
    · rcases le_total ‖z‖ r with le|ge
      · exact Or.inl le
      · exact Or.inr ⟨ge,hz⟩
  refine ⟨F,(innerC.union_of_isClosed outerC (isClosed_le continuous_norm continuous_const) ck.isClosed).mono fits,keep,?_⟩
  intro z hz
  rcases fits hz with inside|outside
  · rw [keep z inside]
    exact core z inside
  · change Q z (F z)
    dsimp only [F]
    rw [dite_eq_left outside]
    exact outer ⟨z,outside⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_low_transverse_material_disk_extends_to_every_compact_radially_star_shaped_regular_central_region_with_arbitrarily_small_height
