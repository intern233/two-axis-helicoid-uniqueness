import TwoAxisHelicoid.PaperLogRectanglePhysicalVolume
import TwoAxisHelicoid.PaperACartesianDiskInAnyCentralAngleOfAnActualSpiralStripHasAQuantifiedContinuousPolarInverse
import TwoAxisHelicoid.GraphPhysicalGeometry
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory Manifold Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure

private theorem area_of_projected_chart
    (s:PaperSurface){a:ℝ}(ap:0<a)(p:s.carrier)(E:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))
    (orth:∀x y,E x ⬝ᵥ E y=x ⬝ᵥ y){U:Set ℂ}(op:IsOpen U){φ:ℂ→s.carrier}{u:ℂ→ℝ}
    (smooth:∀z∈U,ContDiffAt ℝ ∞ u z)
    (graph:∀z∈U,E (a • s.position (φ z)-a • s.position p)=euclideanGraph u z):
    IsOpen (φ '' U) ∧ volume U≤(ENNReal.ofReal a)^2*s.physicalRiemannianArea (φ '' U):=by
  let X:=fun z:ℂ=>s.position (φ z)
  let G:=euclideanGraph u
  let H:=fun z=>E.symm (G z)+a • s.position p
  have same(z:ℂ)(hz:z∈U):(a • X)=ᶠ[𝓝 z] H:=by
    filter_upwards [op.mem_nhds hz] with w hw
    have e:=congrArg E.symm (graph w hw)
    rw [E.symm_apply_apply] at e
    exact sub_eq_iff_eq_add.mp e
  have d(z:ℂ)(hz:z∈U):HasFDerivAt (a • X) (E.symm.toContinuousLinearMap.comp (fderiv ℝ G z)) z:=
    ((E.symm.hasFDerivAt.comp z ((euclideanGraph_contDiffAt (smooth z hz)).differentiableAt (by simp)).hasFDerivAt).add_const _).congr_of_eventuallyEq (same z hz)
  have im(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ X z ∧ Injective (fderiv ℝ X z):=by
    have sm:ContDiffAt ℝ ∞ (a • X) z:=
      ((E.symm.contDiff.contDiffAt.comp z (euclideanGraph_contDiffAt (smooth z hz))).add contDiffAt_const).congr_of_eventuallyEq (same z hz)
    have orig:ContDiffAt ℝ ∞ X z:=by simpa only [Pi.smul_apply,inv_smul_smul₀ ap.ne',Function.comp_def] using sm.const_smul a⁻¹
    have id:a • fderiv ℝ X z=E.symm.toContinuousLinearMap.comp (fderiv ℝ G z):=
      ((orig.differentiableAt (by simp)).hasFDerivAt.const_smul a).fderiv.symm.trans (d z hz).fderiv
    refine ⟨orig,fun v w e=>euclideanGraph_immersion ((smooth z hz).differentiableAt (by simp)) (E.symm.injective ?_)⟩
    change (E.symm.toContinuousLinearMap.comp (fderiv ℝ G z)) v=(E.symm.toContinuousLinearMap.comp (fderiv ℝ G z)) w
    rw [←id];simp only [_root_.smul_apply,e]
  have inj:InjOn φ U:=by
    intro z hz w hw e
    have eq:euclideanGraph u z=euclideanGraph u w:=(graph z hz).symm.trans (e ▸ graph w hw)
    exact Complex.ext (congrFun eq 0) (congrFun eq 1)
  obtain ⟨Φ,rep,dom⟩:=embedded_surface_parameter_partial_chart s.closedEmbedding.isEmbedding s.regular_charts ⟨U,op⟩ (fun z hz=>(im z hz).1) (fun z hz=>(im z hz).2) inj
  have openImage:IsOpen (φ '' U):=by
    have eq:Φ '' Φ.source=Φ.target:=by
      ext q;constructor
      · rintro ⟨z,hz,rfl⟩;exact Φ.map_source' hz
      · intro h;exact ⟨Φ.symm q,Φ.symm.map_source' h,Φ.right_inv' h⟩
    rw [rep,dom] at eq
    change φ '' U=Φ.target at eq
    rw [eq];exact Φ.open_target
  have area:=rescaled_parameter_riemannian_area_lower (s:=s) ap (show (0:ℝ)<1 by norm_num) Φ op.measurableSet (show U⊆Φ.source from dom ▸ Subset.rfl)
  rw [rep] at area
  have bound(z:ℂ)(hz:z∈U)(v:ℂ):1*‖v‖≤‖fderiv ℝ (fun w:ℂ=>a • coordinateToEuclidean (s.position (φ w))) z v‖:=by
    have eq:(fun w:ℂ=>a • coordinateToEuclidean (s.position (φ w)))=coordinateToEuclidean ∘ (a • X):=by funext w;exact (map_smul coordinateToEuclidean a _).symm
    rw [eq,(coordinateToEuclidean.hasFDerivAt.comp z (d z hz)).fderiv,one_mul]
    change ‖v‖≤‖coordinateToEuclidean (E.symm (fderiv ℝ G z v))‖
    have iso:=orthogonal_coord_norm_eq orth (E.symm (fderiv ℝ G z v))
    rw [E.apply_symm_apply] at iso
    rw [←iso]
    exact euclideanGraph_speed_lower ((smooth z hz).differentiableAt (by simp)) v
  have res:=area bound
  rw [normalized_modelHaar_area_factor] at res
  exact ⟨openImage,by simpa only [one_pow,ENNReal.ofReal_one,one_mul] using res⟩

/-- Every distinct sheet crossing an open planar disk accounts for its whole projected area, even when the sheets are arbitrarily close. Only continuity of their heights and transversality of the actual material are required. -/
theorem distinct_transverse_material_components_in_a_true_original_spiral_gap_have_total_area_at_least_the_number_of_components_times_their_common_projected_area
    (s:PaperSurface){a:ℝ}(ap:0<a)(p:s.carrier)(E:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))
    (orth:∀x y,E x ⬝ᵥ E y=x ⬝ᵥ y){U:Set ℂ}(op:IsOpen U)
    (S:Set s.carrier){m:ℕ}(u:Fin m→ℂ→ℝ)(K:Fin m→Set s.carrier)
    (dis:Pairwise (Disjoint on K))(within:∀i,K i⊆S)
    (cu:∀i,ContinuousOn (u i) U)
    (realized:∀i,∀w∈U,∃q∈K i,E (a • s.position q-a • s.position p)=euclideanGraph (u i) w)
    (transverse:∀i,∀q∈K i,∃n:E3,TubeUnitNormalAt (fun v=>E (a • s.position v-a • s.position p)) q n ∧ n 2≠0):
    (m:ℝ≥0∞)*volume U≤(ENNReal.ofReal a)^2*s.physicalRiemannianArea S:=by
  classical
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :Nonempty s.carrier:=⟨p⟩
  let Z₀:=fun v=>a • s.position v-a • s.position p
  let Z:=fun v=>E (Z₀ v)
  have emb:IsEmbedding Z:=E.toHomeomorph.isEmbedding.comp
    ((Homeomorph.subRight (a • s.position p)).isEmbedding.comp ((Homeomorph.smulOfNeZero a ap.ne').isEmbedding.comp s.closedEmbedding.isEmbedding))
  have reg(v:s.carrier):RegularImmersionChart Z (chartAt ℂ v):=by
    let e:=chartAt ℂ v
    have reg₀:RegularImmersionChart Z₀ e:=by simpa only [Z₀,smul_sub] using regular_chart_positive_dilation (s.regular_charts v) ap (s.position p)
    intro w hw
    refine ⟨E.contDiff.contDiffAt.comp w (reg₀ w hw).1,?_⟩
    change Injective (fderiv ℝ (E ∘ (Z₀ ∘ e.symm)) w)
    rw [E.comp_fderiv];exact E.injective.comp (reg₀ w hw).2
  have minimal(v:s.carrier):coordinateMeanCurvature (Z ∘ (chartAt ℂ v).symm) ((chartAt ℂ v) v)=0:=by
    have old:=coordinate_minimal_dilation_translation ap.ne' (s.position p) (s.minimal v)
    simpa only [Z,Z₀,zero_add,smul_sub,Function.comp_def] using coordinate_minimal_orthogonal_affine E orth 0 old
  let φ:=fun i=>invFun Z ∘ euclideanGraph (u i)
  have eq(i:Fin m)(z:ℂ)(hz:z∈U):φ i z∈K i ∧ Z (φ i z)=euclideanGraph (u i) z:=by
    obtain ⟨v,hv,e⟩:=realized i z hz
    have same:φ i z=v:=by change invFun Z (euclideanGraph (u i) z)=v;rw [←e];exact leftInverse_invFun emb.injective v
    exact ⟨same.symm ▸ hv,same.symm ▸ e⟩
  have smooth(i:Fin m)(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ (u i) z:=by
    have c:ContinuousOn (euclideanGraph (u i)) U:=by
      apply continuousOn_pi.mpr
      intro k;fin_cases k
      · exact Complex.continuous_re.continuousOn
      · exact Complex.continuous_im.continuousOn
      · exact cu i
    have lift:ContinuousOn (φ i) U:=emb.isInducing.continuousOn_iff.mpr (c.congr fun w hw=>(eq i w hw).2)
    obtain ⟨n,normal,trans⟩:=transverse i _ (eq i z hz).1
    exact (a_continuous_transverse_material_cartesian_sheet_of_an_embedded_minimal_immersion_is_a_classical_minimal_graph
      emb reg minimal normal trans ((lift z hz).continuousAt (op.mem_nhds hz)) (((cu i) z hz).continuousAt (op.mem_nhds hz))
      (by filter_upwards [op.mem_nhds hz] with w hw;exact (eq i w hw).2)).1
  let D:=fun i=>φ i '' U
  let μ:=s.physicalRiemannianArea
  have area(i:Fin m):IsOpen (D i) ∧ volume U≤(ENNReal.ofReal a)^2*μ (D i):=
    area_of_projected_chart s ap p E orth op (smooth i) (fun z hz=>(eq i z hz).2)
  have sub(i:Fin m):D i⊆K i:=by rintro _ ⟨w,hw,rfl⟩;exact (eq i w hw).1
  have separate:Pairwise (Disjoint on D):=fun i j ne=>(dis ne).mono (sub i) (sub j)
  calc
    _=∑_i:Fin m,volume U:=by simp [nsmul_eq_mul]
    _≤∑i:Fin m,(ENNReal.ofReal a)^2*μ (D i):=Finset.sum_le_sum fun i _=>(area i).2
    _=(ENNReal.ofReal a)^2*μ (⋃i,D i):=by rw [measure_iUnion separate (fun i=>(area i).1.measurableSet),tsum_fintype,Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left (measure_mono (iUnion_subset fun i=>(sub i).trans (within i))) bot_le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.distinct_transverse_material_components_in_a_true_original_spiral_gap_have_total_area_at_least_the_number_of_components_times_their_common_projected_area
