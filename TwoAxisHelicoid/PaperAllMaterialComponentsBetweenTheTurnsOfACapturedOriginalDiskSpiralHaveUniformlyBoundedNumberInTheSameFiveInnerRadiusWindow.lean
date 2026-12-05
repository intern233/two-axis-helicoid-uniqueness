import TwoAxisHelicoid.PaperDifferentTransverseMaterialComponentsOfAnActualOriginalSpiralGapEachConsumeTheWholeAreaOfAnyCommonCartesianDiskInThatGap
import TwoAxisHelicoid.PaperAtEveryTrueNonzeroSingularityEveryOriginalSampleReachesACurvatureCoreWhoseEntirePhysicalWindowHasUniversalNormalizedAreaAtEachPrescribedRadius
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory Complex InnerProductSpace Matrix Manifold
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure

/-- Every material component between the turns, regardless of its orientation, covers the same projected disk of radius half the inner scale. Its part over that disk stays inside five inner radii of the actual center. -/
theorem the_number_of_all_distinct_material_components_in_a_true_spiral_gap_is_bounded_by_its_five_inner_radius_area_ratio
    (s:PaperSurface){a:ℝ}(ap:0<a)(p:s.carrier){V:Set s.carrier}{t β ℓ R C₁ C₂ C₃ ε:ℝ}{n:ℕ}
    (d:ThinSlabVerticalDisk s.carrier (fun v=>a • s.position v-a • s.position p) V t β)
    (hp:ThinSlabPairIII11 d C₁ 8 p ℓ)(turns:24≤n)(ep:0<ε)(small:ε≤1/1000)
    (total:2*Real.pi*(n:ℝ)*ε≤1/100)(big:8≤C₂)(room:8*C₂*100*ℓ<R)
    (g:ThinSlabPairGraph d p ℓ R n ε C₂ C₃)(band:GenuineOriginalTurnGapGeometry d g):
    let Z:=fun v=>band.frame (a • s.position v-a • s.position p)
    let u:=fun x:ℝ×ℝ=>band.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
    let gap:=otherHalfBandSpace ((3/4:ℝ)*ℓ) ((7/24:ℝ)*R/C₂) (g.α+Real.pi/2)
      (g.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2) u
    let X:=fun v=>a • coordinateToEuclidean (s.position v)
    ∀{m:ℕ}(mark:Fin m→s.carrier), (∀i,mark i∈V ∧ Z (mark i)∈gap) →
    (∀i j,i≠j → Z (mark j)∉connectedComponentIn (gap ∩ Z '' V) (Z (mark i))) →
    (m:ℝ)*Real.pi*(ℓ/2)^2≤a^2*s.physicalRiemannianArea.real (X ⁻¹' ball (X p) (5*ℓ)):=by
  intro Z u gap X m mark living diff
  classical
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _:=s.physical_sigmaCompactSpace
  let μ:=s.physicalRiemannianArea
  let _ :IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  let lo:=g.α+Real.pi/2
  let hi:=g.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2
  let strip:=otherHalfBandStrip ((3/4:ℝ)*ℓ) ((7/24:ℝ)*R/C₂) lo hi
  let E:=gap ∩ Z '' V
  let components:=fun i=>connectedComponentIn E (Z (mark i))
  let S:=X ⁻¹' ball (X p) (5*ℓ)
  let K:=fun i=>Z ⁻¹' components i ∩ S
  have lp:=hp.s_pos
  have cp:0<C₂:=by linarith
  have rad:3*ℓ<(7/24:ℝ)*R/C₂:=by
    apply (lt_div_iff₀ cp).mpr
    nlinarith only [room,mul_pos cp lp]
  have n₁:(23:ℝ)≤((n-1:ℕ):ℝ):=by exact_mod_cast (show 23≤n-1 by omega)
  have rel:((n-1:ℕ):ℝ)+1=(n:ℝ):=by exact_mod_cast Nat.sub_add_cancel (by omega :1≤n)
  have data:=band.interior
  simp only [sub_self,sub_zero] at data
  have parts(i:Fin m):= (data.2 (mark i) (living i).1 (living i).2).2
  choose heights con gapBound compEq using parts
  let φ:=g.α+2*Real.pi
  let z:ℂ:=((2*ℓ:ℝ):ℂ)*Complex.exp ((φ:ℂ)*I)
  let xy:=centralMaterialPolarInverse φ
  let D:=ball z (ℓ/2)
  have eqRad:2*ℓ/4=ℓ/2:=by ring
  obtain ⟨_,cc,inv,quant⟩:=a_cartesian_disk_about_a_central_original_spiral_ray_has_a_quantified_continuous_polar_inverse φ (show 0<2*ℓ by positivity)
  rw [eqRad] at cc quant
  have inStrip(w:ℂ)(hw:w∈D):xy w∈strip:=by
    obtain ⟨low,high,angle⟩:=quant w hw
    exact ⟨⟨by linarith only [low,lp],by linarith only [high,rad,lp]⟩,⟨by dsimp [φ,lo] at *;linarith only [(abs_lt.mp angle).1,Real.pi_pos],by dsimp [φ,hi] at *;nlinarith only [(abs_lt.mp angle).2,n₁,Real.pi_pos]⟩⟩
  obtain ⟨_,aheight,_,_,choice,_,_,_,atR,_⟩:=the_graph_of_any_true_disk_blowup_pair_has_ordered_turns_and_small_inner_height_without_global_slab_thickness d hp turns ep small total big (le_refl 100) room g
  have absH(v:ℂ):|band.u v|=|aheight v|:=by
    rcases band.choice with ⟨_,h⟩|⟨_,h⟩ <;> rcases choice with ⟨_,_,l⟩|⟨_,_,l⟩ <;> simp [h,l]
  have hd(w:ℂ)(hw:w∈D)(t':ℝ)(alt:t'=(xy w).2 ∨ t'=(xy w).2+2*Real.pi):
      |u ((xy w).1,t')|≤(176/100:ℝ)*ℓ:=by
    obtain ⟨low,high,angle⟩:=quant w hw
    change |band.u _|≤_
    rw [absH]
    apply atR _ ⟨by linarith only [lp,low],by linarith only [lp,high]⟩
    obtain ⟨l,h⟩:=(inStrip w hw).2
    change g.α+Real.pi/2 < (xy w).2 at l
    change (xy w).2<g.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2 at h
    rcases alt with rfl | rfl <;> constructor <;> nlinarith only [l,h,rel,Real.pi_pos]
  let h:=fun i=>heights i ∘ xy
  have eq(i:Fin m)(w:ℂ)(hw:w∈D):
      otherHalfBandMap ((xy w).1,(xy w).2,h i w)=euclideanGraph (h i) w:=by
    have id:spatialGraphProjection 0 1 (otherHalfBandMap ((xy w).1,(xy w).2,h i w))=w:=
      (spatialGraphProjection_otherHalfBandMap _).trans (inv w)
    ext k;fin_cases k
    · exact congrArg Complex.re id
    · exact congrArg Complex.im id
    · rfl
  have Zemb:IsEmbedding Z:=band.frame.toHomeomorph.isEmbedding.comp d.closedEmbedding.isEmbedding
  have bounds(i:Fin m)(w:ℂ)(hw:w∈D): |h i w|≤(176/100:ℝ)*ℓ:=by
    have mid:=gapBound i _ (inStrip w hw)
    exact abs_le.mpr ⟨((abs_le.mp (hd w hw _ (Or.inr rfl))).1.trans mid.1.le),mid.2.le.trans (abs_le.mp (hd w hw _ (Or.inl rfl))).2⟩
  have all(i:Fin m)(w:ℂ)(hw:w∈D):∃q∈K i,Z q=euclideanGraph (h i) w:=by
    have hit:euclideanGraph (h i) w∈components i:=by
      change euclideanGraph (h i) w∈connectedComponentIn _ _
      rw [compEq i]
      exact ⟨xy w,inStrip w hw,eq i w hw⟩
    obtain ⟨q,qv,e⟩:euclideanGraph (h i) w∈Z '' V:=(connectedComponentIn_subset _ _ hit).2
    refine ⟨q,⟨show Z q∈components i from e.symm ▸ hit,?_⟩,e⟩
    have id:‖coordinateToEuclidean (Z q)‖=dist (X q) (X p):=by
      change ‖coordinateToEuclidean (band.frame _)‖=_
      rw [orthogonal_coord_norm_eq band.orthogonal,map_sub,map_smul,map_smul];rfl
    have sq:=norm_coord_sq (euclideanGraph (h i) w)
    change ‖coordinateToEuclidean (euclideanGraph (h i) w)‖^2=w.re^2+w.im^2+(h i w)^2 at sq
    have wr:‖w‖<5*(2*ℓ)/4:=(quant w hw).2.1
    have plane:‖w‖^2=w.re^2+w.im^2:=by rw [Complex.sq_norm,Complex.normSq_apply];ring
    have vv:=pow_le_pow_left₀ (abs_nonneg _) (bounds i w hw) 2
    rw [sq_abs] at vv
    change dist (X q) (X p)<5*ℓ
    rw [←id,e]
    nlinarith only [sq,plane,vv,sq_nonneg ‖coordinateToEuclidean (euclideanGraph (h i) w)‖,lp,
      mul_self_lt_mul_self (norm_nonneg _) wr,mul_pos lp lp]
  have separate:Pairwise (Disjoint on K):=by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro q qi qj
    have ci:components i=components j:=(connectedComponentIn_eq qi.1).trans (connectedComponentIn_eq qj.1).symm
    apply diff i j ne
    change Z (mark j)∈components i
    rw [ci];exact mem_connectedComponentIn ⟨(living j).2,mark j,(living j).1,rfl⟩
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨_,nu⟩:=a_geometric_unit_normal_on_the_actual_raw_image_is_a_tube_unit_normal_in_each_original_chart s normal
  have trans(i:Fin m)(q:s.carrier)(iq:q∈K i):∃ν:E3,TubeUnitNormalAt Z q ν ∧ ν 2≠0:=by
    obtain ⟨ingap,v,hv,eq'⟩:=connectedComponentIn_subset _ _ iq.1
    have nq:=the_true_tube_unit_normal_is_preserved_by_an_actual_dilation_translation_and_orthogonal_frame (nu q) band.frame band.orthogonal ap (a • s.position p)
    exact ⟨_,nq,(data.2 q (Zemb.injective eq' ▸ hv) ingap).1 _ nq⟩
  have lower:=distinct_transverse_material_components_in_a_true_original_spiral_gap_have_total_area_at_least_the_number_of_components_times_their_common_projected_area s ap p band.frame band.orthogonal (U:=D) isOpen_ball S h K separate (fun _=>inter_subset_right) (fun i=>(con i).comp cc (fun w hw=>inStrip w hw)) all trans
  have propX:IsProperMap X:=(Homeomorph.smulOfNeZero a ap.ne').isProperMap.comp (surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap)
  have fin:μ S≠⊤:=((measure_mono (preimage_mono (ball_subset_closedBall):S⊆X ⁻¹' closedBall (X p) (5*ℓ))).trans_lt (propX.isCompact_preimage (isCompact_closedBall _ _)).measure_lt_top).ne
  have bw:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) fin) lower
  change _ ≤ ((ENNReal.ofReal a)^2*μ S).toReal at bw
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal ap.le,ENNReal.toReal_natCast] at bw
  have vol:(volume D).toReal=Real.pi*(ℓ/2)^2:=by
    rw [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity:0≤ℓ/2)]
    simp [mul_comm]
  rw [vol] at bw
  change (m:ℝ)*Real.pi*(ℓ/2)^2≤a^2*(μ S).toReal
  simpa only [mul_assoc] using bw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_number_of_all_distinct_material_components_in_a_true_spiral_gap_is_bounded_by_its_five_inner_radius_area_ratio
