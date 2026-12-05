import TwoAxisHelicoid.PaperTheEntireOpenGapBetweenGenuineConsecutiveOriginalTurnsIsTransverseAndEveryMaterialComponentIsAGlobalGraph
import TwoAxisHelicoid.PaperTrueOriginalUnitNormalAndShortPhysicalPathsTransportThroughTheActualCenteredDiskFrames
import TwoAxisHelicoid.PaperTheMacroscopicInterleavingBandContainsAnOppositelyOrientedActualVerticalSecantAtTheOriginalCurvatureScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A second, true material sheet on the entire polar strip, with a nearby
anchor and strictly opposite orientation everywhere on the second sheet. -/
structure OppositelyOrientedOriginalInterleavingSheets (s:PaperSurface)
    (N:E3→E3)(a:ℝ)(q:s.carrier)(ℓ L:ℝ)(n:ℕ)(ε:ℝ) where
  first : OriginalAnchoredBlowupGraph (fun w=>a • coordinateToEuclidean (s.position w))
    (fun w=>a • s.position w) q ℓ L n ε 0
  anchor : s.carrier
  anchorDistance : dist (a • coordinateToEuclidean (s.position anchor)) (a • coordinateToEuclidean (s.position q))<6*ℓ
  secondHeight : ℝ×ℝ→ℝ
  disk : Set s.carrier
  data :
    let low:=first.α+Real.pi/2
    let high:=first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2
    let rin:=(3/4:ℝ)*ℓ
    let rout:=(7/12:ℝ)*L
    let u:ℝ×ℝ→ℝ:=fun x=>first.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
    let Z:=fun p=>first.T (a • s.position p-a • s.position q)
    let gap:=otherHalfBandSpace rin rout low high u
    let strip:=otherHalfBandStrip rin rout low high
    let X:=coordinateToEuclidean ∘ s.position
    let f:=fun p:s.carrier=>first.T (surfaceCartesianEquiv (N (X p))) 2
    let mark:=first.Ψ ((Real.log ℓ:ℂ)+((first.α+Real.pi:ℝ):ℂ)*I)
    let component:=connectedComponentIn (gap ∩ Z '' disk) (Z anchor)
    anchor∈disk ∧ Z anchor∈gap ∧ ContinuousOn secondHeight strip ∧
      (∀x∈strip,u (x.1,x.2+2*Real.pi)<secondHeight x ∧ secondHeight x<u x) ∧
      component = otherHalfStripGraph rin rout low high secondHeight ∧
      ∀p:s.carrier,Z p∈component → f mark*f p<0

theorem a_true_original_curvature_core_capturing_its_nearby_sheets_has_a_genuine_oppositely_oriented_macroscopic_sheet
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℝ}(ap:0<a)(q:s.carrier){ℓ R C₂ C₃ t:ℝ}{n:ℕ}{ε:ℝ} (lp:0<ℓ)
    (turns:24≤n)(sp:0≤ε)(eps:ε<1)(slope:ε*(2*Real.pi*(n:ℝ)+1)≤1)
    (macroscopic:ℓ<(7/12:ℝ)*(R/(2*C₂))) {V:Set s.carrier}
    (d:ThinSlabVerticalDisk s.carrier (fun p=>a • s.position p-a • s.position q) V (t/2) 2)
    (g:ThinSlabPairGraph d q ℓ R n ε C₂ C₃) (band:GenuineOriginalTurnGapGeometry d g)
    (capture:∀p:s.carrier,dist (a • coordinateToEuclidean (s.position p)) (a • coordinateToEuclidean (s.position q))<6*ℓ → p∈V):
    Nonempty (OppositelyOrientedOriginalInterleavingSheets s N a q ℓ (R/(2*C₂)) n ε) := by
  classical
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=fun p:s.carrier=>a • s.position p
  let Y₀:=fun p:s.carrier=>Y p-Y q
  let Z:=fun p:s.carrier=>band.frame (Y p-Y q)
  let f:=fun p:s.carrier=>band.frame (surfaceCartesianEquiv (N (X p))) 2
  have Q:Y₀ q=0:=sub_self _
  have reg(u:s.carrier):RegularImmersionChart Y (chartAt ℂ u):=by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts u) ap 0
  have minimal(u:s.carrier):coordinateMeanCurvature (Y ∘ (chartAt ℂ u).symm) ((chartAt ℂ u) u)=0:=by
    simpa only [Y,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation ap.ne' 0 (s.minimal u)
  have eq(w:s.carrier):(coordinateToEuclidean ∘ Y₀) w=a • X w-a • X q:=by
    simp only [X,Y,Y₀,Function.comp_apply,map_sub,map_smul]
  have cur(w:s.carrier):surfaceCurvatureScale Y₀ w=surfaceCurvatureScale Y w:=surfaceCurvatureScale_sub reg minimal q w
  obtain ⟨θ,start,finish,near⟩:=g.near_center
  have path:=thin_slab_intrinsic_distance_gives_a_short_original_physical_path d (by positivity:0<3*ℓ)
    (near.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity:0<3*ℓ)).mpr (by linarith)))
  have short: HasShortPhysicalPath (fun p=>a • X p) q (g.Ψ ((Real.log ℓ:ℂ)+(θ:ℂ)*I)) (3*ℓ) :=by
    simpa only [one_mul] using path.of_dist_scale (by norm_num:0<(1:ℝ)) (fun i j=>by rw [eq,eq,dist_sub_right,one_mul])
  have product:AlmostFlatMultigraph (fun w=>Y w-Y q) (surfaceCurvatureScale Y)
      band.frame g.Ψ band.u (ℓ/4) (R/(2*C₂)) g.α n ε :=by
    have h:=band.primary
    change AlmostFlatMultigraph (fun w=>Y₀ w-Y₀ q) (surfaceCurvatureScale Y₀) _ _ _ _ _ _ _ _ at h
    rw [Q,show (fun w=>Y₀ w-0)=Y₀ by funext w;simp,show surfaceCurvatureScale Y₀=surfaceCurvatureScale Y from funext cur] at h
    exact h
  let G:OriginalAnchoredBlowupGraph (fun p=>a • X p) Y q ℓ (R/(2*C₂)) n ε 0 :=
    ⟨band.frame,g.Ψ,band.u,g.α,product,g.injOn,fun w _ _ _=>by simp,θ,start,finish,short⟩
  have outer:ℓ<R/(2*C₂):=by linarith
  obtain ⟨p,close,opposed,inside⟩ := the_true_inner_turn_gap_contains_a_nearby_physical_point_of_the_other_orientation_on_its_precise_polar_band normal ap lp outer macroscopic turns sp eps slope G band.order
  have pin:p∈V:=capture p close
  let low:=g.α+Real.pi/2
  let high:=g.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2
  let u:ℝ×ℝ→ℝ:=fun x=>band.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
  let gap:=otherHalfBandSpace ((3/4:ℝ)*ℓ) ((7/12:ℝ)*(R/(2*C₂))) low high u
  let mark:=g.Ψ ((Real.log ℓ:ℂ)+((g.α+Real.pi:ℝ):ℂ)*I)
  have inside':Z p∈gap:=inside
  change f mark*f p≤0 at opposed
  have Z_eq:(fun w=>band.frame (Y₀ w-Y₀ q))=Z:=by funext w;rw [Q,sub_zero]
  have radius : (7/24:ℝ)*R/C₂=(7/12:ℝ)*(R/(2*C₂)) := by ring
  have all:=band.interior
  dsimp only at all
  change _ ∧ ∀ w∈V, (fun w=>band.frame (Y₀ w-Y₀ q)) w∈otherHalfBandSpace ((3/4:ℝ)*ℓ) ((7/24:ℝ)*R/C₂) low high u → _ at all
  rw [Z_eq,radius] at all
  obtain ⟨cn,norm⟩:=a_geometric_unit_normal_on_the_actual_raw_image_is_a_tube_unit_normal_in_each_original_chart s normal
  have actual(w:s.carrier): TubeUnitNormalAt Z w (coordinateToEuclidean (band.frame (surfaceCartesianEquiv (N (X w))))) :=
    the_true_tube_unit_normal_is_preserved_by_an_actual_dilation_translation_and_orthogonal_frame (norm w) band.frame band.orthogonal ap (a • s.position q)
  have ne(w:s.carrier)(win:w∈V)(wg:Z w∈gap):f w≠0:=(all.2 w win wg).1 _ (actual w)
  have e0:ℓ/4<ℓ:=by linarith
  have mw: (Real.log ℓ:ℂ)+((g.α+Real.pi:ℝ):ℂ)*I∈almostFlatLogRegion (ℓ/4) (R/(2*C₂)) g.α n:=by
    have h:(24:ℝ)≤(n:ℝ):=by exact_mod_cast turns
    refine ⟨?_,?_,?_,?_⟩ <;> simp
    · exact Real.log_lt_log (by positivity) e0
    · exact Real.log_lt_log lp outer
    · exact Real.pi_pos
    · nlinarith only [h,Real.pi_pos]
  have strictMark : f mark≠0 := by
    have h:=every_anchored_original_multigraph_has_a_single_strictly_oriented_vertical_normal_sign normal ap sp eps G _ mw _ mw
    change 0<f mark*f mark at h
    intro zero;rw [zero,zero_mul] at h;exact lt_irrefl _ h
  have sign : f mark*f p<0:=lt_of_le_of_ne opposed (mul_ne_zero strictMark (ne p pin inside'))
  obtain ⟨g₂,cv,bounds,component⟩:=(all.2 p pin inside').2
  simp only [sub_self,sub_zero] at component
  have emb:IsEmbedding Z:=band.frame.toHomeomorph.isEmbedding.comp d.closedEmbedding.isEmbedding
  have cf:Continuous f:=(continuous_apply (2:Fin 3)).comp (band.frame.continuous.comp (surfaceCartesianEquiv.continuous.comp cn))
  refine ⟨⟨G,p,close,g₂,V,pin,inside',cv,bounds,component,?_⟩⟩
  intro r hr
  have same := the_sign_of_a_transverse_material_normal_component_is_constant_on_each_ambient_sheet emb cf ne pin inside' r hr
  rcases mul_neg_iff.mp sign with h|h <;> rcases mul_pos_iff.mp same with g|g
  · linarith only [h.2,g.1]
  · exact mul_neg_of_pos_of_neg h.1 g.2
  · exact mul_neg_of_neg_of_pos h.1 g.2
  · linarith only [h.2,g.1]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_original_curvature_core_capturing_its_nearby_sheets_has_a_genuine_oppositely_oriented_macroscopic_sheet

