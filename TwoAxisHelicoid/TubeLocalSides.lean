import TwoAxisHelicoid.TubeLocalDistance

/-!
The two local sides of an embedded regular surface.

Near a surface point, the normal coordinate `τ` of a chart describes the
two sides `{τ > 0}` and `{τ < 0}`: each lies in a preconnected set of
points off the surface (the image of a product `ball × (0, ε)` under the
normal map), contained in any prescribed ball around the point. Together
with `d = |τ|` this lets a union of components of `B \ Σ` be described
near the surface by a choice of sides.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ}

set_option maxHeartbeats 4000000 in
/-- Local sides of the surface near one of its points. -/
theorem tube_local_sides (embedded : IsClosedEmbedding Y) {e : OpenPartialHomeomorph M ℂ}
    (hr : RegularImmersionChart Y e) {m₀ : M} (hm₀ : m₀∈e.source) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ (τ : 𝔼 → ℝ) (Spos Sneg : Set 𝔼),IsPreconnected Spos ∧ IsPreconnected Sneg ∧
      Spos⊆ball (coordinateToEuclidean (Y m₀)) ρ ∧ Sneg⊆ball (coordinateToEuclidean (Y m₀)) ρ ∧
      (∀ y∈Spos,y∉range (coordinateToEuclidean ∘ Y)) ∧
      (∀ y∈Sneg,y∉range (coordinateToEuclidean ∘ Y)) ∧
      ∀ᶠ y in 𝓝 (coordinateToEuclidean (Y m₀)),ContDiffAt ℝ ∞ τ y ∧
        infDist y (range (coordinateToEuclidean ∘ Y))=|τ y| ∧ (0<τ y → y∈Spos) ∧
          (τ y<0 → y∈Sneg) := by
  have hz : e m₀∈e.target := e.map_source hm₀
  have nearTarget : ∀ᶠ w in 𝓝 (e m₀),w∈e.target := e.open_target.mem_nhds hz
  have parallel : Injective (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀)+
      (0:ℝ)•fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e m₀)) := by
    intro a b hab
    apply tube_chart_position_injective hr hz
    have h1 : ∀ c,(fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀)+
        (0:ℝ)•fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e m₀)) c=
          fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀) c := fun c => by
      show fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀) c+
        (0:ℝ)•fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e m₀) c=_
      rw [zero_smul,add_zero]
    rw [h1,h1] at hab
    exact hab
  obtain ⟨D⟩ := normal_coordinate_data (P := coordinateToEuclidean ∘ (Y ∘ e.symm))
    (N := euclideanUnitChartNormal (Y ∘ e.symm)) (z₀ := e m₀) (t₀ := 0) (n := ∞) (by simp)
    (nearTarget.mono fun w hw => tube_chart_position_contDiffAt hr hw)
    (nearTarget.mono fun w hw => tube_chart_normal_contDiffAt hr hw)
    (nearTarget.mono fun w hw => tube_chart_normal_unit hr hw)
    (nearTarget.mono fun w hw => tube_chart_normal_tangent hr hw)
    parallel
  have center : (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀)+
      (0:ℝ)•euclideanUnitChartNormal (Y ∘ e.symm) (e m₀)=coordinateToEuclidean (Y m₀) := by
    rw [zero_smul,add_zero]
    simp only [Function.comp_apply,e.left_inv hm₀]
  have centerζ := D.center_ζ
  have smoothτ := D.smooth_τ
  have smoothζ := D.smooth_ζ
  have right := D.right
  have centerτ := D.center_τ
  rw [center] at centerζ centerτ smoothτ smoothζ right
  -- The neighbourhood on which the normal map has the left inverse.
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp D.left
  obtain ⟨δ,δpos,hδ⟩ := Metric.mem_nhds_iff.mp hV
  have emb := tube_surface_isEmbedding embedded
  have srcNhd : e.source∩e ⁻¹' U∈𝓝 m₀ :=
    Filter.inter_mem (e.open_source.mem_nhds hm₀) ((e.continuousAt hm₀).preimage_mem_nhds hU)
  rw [emb.isInducing.nhds_eq_comap m₀] at srcNhd
  obtain ⟨O,hO,hOsub⟩ := Filter.mem_comap.mp srcNhd
  obtain ⟨ε,εpos,hε⟩ := Metric.mem_nhds_iff.mp hO
  have nearestNear : ∀ᶠ y in 𝓝 (coordinateToEuclidean (Y m₀)),
      infDist y (range (coordinateToEuclidean ∘ Y))=|D.τ y| := by
    filter_upwards [Metric.ball_mem_nhds (coordinateToEuclidean (Y m₀))
      (lt_min (half_pos εpos) δpos)] with y hy
    obtain ⟨m,hdist,nearest⟩ := tube_exists_nearest embedded ⟨m₀⟩ y
    have dy : dist y (coordinateToEuclidean (Y m))≤dist y (coordinateToEuclidean (Y m₀)) :=
      nearest m₀
    have hyc : dist y (coordinateToEuclidean (Y m₀))<min (ε/2) δ := hy
    have e1 := min_le_left (ε/2) δ
    have e2 := min_le_right (ε/2) δ
    have closeM : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y m₀))<ε := by
      have := dist_triangle (coordinateToEuclidean (Y m)) y (coordinateToEuclidean (Y m₀))
      rw [dist_comm (coordinateToEuclidean (Y m)) y] at this
      linarith
    have mIn : m∈e.source∩e ⁻¹' U := hOsub (hε closeM)
    have unitM := tube_chart_normal_unit hr (e.map_source mIn.1)
    have rep := tube_nearest_normal_representation hr mIn.1 nearest
    obtain ⟨s,hs⟩ : ∃ s,s=⟪euclideanUnitChartNormal (Y ∘ e.symm) (e m),
        y-coordinateToEuclidean (Y m)⟫ := ⟨_,rfl⟩
    rw [← hs] at rep
    have sSmall : |s|<δ := by
      have h1 : |s|≤‖y-coordinateToEuclidean (Y m)‖ := by
        rw [hs]
        have := abs_real_inner_le_norm (euclideanUnitChartNormal (Y ∘ e.symm) (e m))
          (y-coordinateToEuclidean (Y m))
        rwa [unitM,one_mul] at this
      rw [← dist_eq_norm] at h1
      linarith
    have mem : (e m,s)∈U ×ˢ V :=
      ⟨mIn.2,hδ (by rw [mem_ball,dist_zero_right,Real.norm_eq_abs]; exact sSmall)⟩
    have hq := sub mem
    have phi : normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm))
        (euclideanUnitChartNormal (Y ∘ e.symm)) (e m,s)=y := by
      show (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m)+s•euclideanUnitChartNormal (Y ∘ e.symm) (e m)=y
      simp only [Function.comp_apply,e.left_inv mIn.1]
      rw [← rep]
      abel
    have τy : D.τ y=s := by
      have := hq.1
      rw [phi] at this
      exact this
    rw [hdist,τy,dist_eq_norm,rep,norm_smul,unitM,mul_one,Real.norm_eq_abs]
  -- The product neighbourhood on which the sides are parametrized.
  have Φcont : ∀ q : ℂ × ℝ,q.1∈e.target →
      ContinuousAt (normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm))
        (euclideanUnitChartNormal (Y ∘ e.symm))) q := by
    intro q hq
    have hP := (tube_chart_position_contDiffAt hr hq).continuousAt
    have hN := (tube_chart_normal_contDiffAt hr hq).continuousAt
    show ContinuousAt (fun q : ℂ × ℝ => (coordinateToEuclidean ∘ (Y ∘ e.symm)) q.1+
      q.2•euclideanUnitChartNormal (Y ∘ e.symm) q.1) q
    exact (hP.comp continuousAt_fst).add (continuousAt_snd.smul (hN.comp continuousAt_fst))
  have Φcenter : normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm))
      (euclideanUnitChartNormal (Y ∘ e.symm)) (e m₀,0)=coordinateToEuclidean (Y m₀) := center
  have good : {y | infDist y (range (coordinateToEuclidean ∘ Y))=|D.τ y|}∩
      ball (coordinateToEuclidean (Y m₀)) ρ∈𝓝 (coordinateToEuclidean (Y m₀)) :=
    Filter.inter_mem nearestNear (ball_mem_nhds _ hρ)
  rw [← Φcenter] at good
  have pre := (Φcont (e m₀,0) hz).preimage_mem_nhds good
  have T : (normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm))
      (euclideanUnitChartNormal (Y ∘ e.symm)) ⁻¹'
        ({y | infDist y (range (coordinateToEuclidean ∘ Y))=|D.τ y|}∩
          ball (normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm))
            (euclideanUnitChartNormal (Y ∘ e.symm)) (e m₀,0)) ρ))∩(U ×ˢ V)∩
      (e.target ×ˢ univ)∈𝓝 (e m₀,(0:ℝ)) :=
    Filter.inter_mem (Filter.inter_mem pre (prod_mem_nhds hU hV))
      (prod_mem_nhds (e.open_target.mem_nhds hz) Filter.univ_mem)
  obtain ⟨U',hU',V',hV',sub'⟩ := mem_nhds_prod_iff.mp T
  obtain ⟨a,apos,ha⟩ := Metric.mem_nhds_iff.mp hU'
  obtain ⟨η,ηpos,hη⟩ := Metric.mem_nhds_iff.mp hV'
  have inT : ∀ q : ℂ × ℝ,q.1∈ball (e m₀) a → q.2∈ball (0:ℝ) η → q∈_ := fun q h1 h2 =>
    sub' ⟨ha h1,hη h2⟩
  have Ioo_ball (lo hi : ℝ) (hlo : -η≤lo) (hhi : hi≤η) (s : ℝ) (hs : s∈Ioo lo hi) :
      s∈ball (0:ℝ) η := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have contOn (lo hi : ℝ) (hlo : -η≤lo) (hhi : hi≤η) :
      ContinuousOn (normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm))
        (euclideanUnitChartNormal (Y ∘ e.symm))) (ball (e m₀) a ×ˢ Ioo lo hi) := by
    intro q hq
    have h := inT q hq.1 (Ioo_ball lo hi hlo hhi q.2 hq.2)
    exact (Φcont q h.2.1).continuousWithinAt
  have props (lo hi : ℝ) (hlo : -η≤lo) (hhi : hi≤η) (q : ℂ × ℝ)
      (hq : q∈ball (e m₀) a ×ˢ Ioo lo hi) :
      normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm)) (euclideanUnitChartNormal (Y ∘ e.symm)) q∈
          ball (coordinateToEuclidean (Y m₀)) ρ ∧
        infDist (normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm))
          (euclideanUnitChartNormal (Y ∘ e.symm)) q) (range (coordinateToEuclidean ∘ Y))=|q.2| := by
    have h := inT q hq.1 (Ioo_ball lo hi hlo hhi q.2 hq.2)
    obtain ⟨⟨⟨hd,hb⟩,huv⟩,_⟩ := h
    have hd' : infDist (normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm))
        (euclideanUnitChartNormal (Y ∘ e.symm)) q) (range (coordinateToEuclidean ∘ Y))=
          |D.τ (normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm))
            (euclideanUnitChartNormal (Y ∘ e.symm)) q)| := hd
    rw [Φcenter] at hb
    refine ⟨hb,?_⟩
    rw [hd',(sub huv).1]
  have off (lo hi : ℝ) (hlo : -η≤lo) (hhi : hi≤η) (hz0 : (0:ℝ)∉Ioo lo hi) :
      ∀ y∈normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm)) (euclideanUnitChartNormal (Y ∘ e.symm)) ''
        (ball (e m₀) a ×ˢ Ioo lo hi),y∉range (coordinateToEuclidean ∘ Y) := by
    rintro y ⟨q,hq,rfl⟩ hy
    have h := (props lo hi hlo hhi q hq).2
    rw [infDist_zero_of_mem hy] at h
    have : q.2=0 := abs_eq_zero.mp h.symm
    exact hz0 (by rw [← this]; exact hq.2)
  refine ⟨D.τ,
    normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm)) (euclideanUnitChartNormal (Y ∘ e.symm)) ''
      (ball (e m₀) a ×ˢ Ioo 0 η),
    normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm)) (euclideanUnitChartNormal (Y ∘ e.symm)) ''
      (ball (e m₀) a ×ˢ Ioo (-η) 0),
    (((convex_ball _ _).isPreconnected).prod isPreconnected_Ioo).image _ (contOn 0 η (by linarith) le_rfl),
    (((convex_ball _ _).isPreconnected).prod isPreconnected_Ioo).image _ (contOn (-η) 0 le_rfl (by linarith)),
    ?_,?_,off 0 η (by linarith) le_rfl (by simp),off (-η) 0 le_rfl (by linarith) (by simp),?_⟩
  · rintro y ⟨q,hq,rfl⟩
    exact (props 0 η (by linarith) le_rfl q hq).1
  · rintro y ⟨q,hq,rfl⟩
    exact (props (-η) 0 le_rfl (by linarith) q hq).1
  have ζcont : ContinuousAt D.ζ (coordinateToEuclidean (Y m₀)) :=
    smoothζ.self_of_nhds.continuousAt
  have τcont : ContinuousAt D.τ (coordinateToEuclidean (Y m₀)) :=
    smoothτ.self_of_nhds.continuousAt
  have ζnear : ∀ᶠ y in 𝓝 (coordinateToEuclidean (Y m₀)),D.ζ y∈ball (e m₀) a := by
    have := ζcont.preimage_mem_nhds (t := ball (e m₀) a) (by rw [centerζ]; exact ball_mem_nhds _ apos)
    exact this
  have τnear : ∀ᶠ y in 𝓝 (coordinateToEuclidean (Y m₀)),D.τ y∈ball (0:ℝ) η := by
    have := τcont.preimage_mem_nhds (t := ball (0:ℝ) η) (by rw [centerτ]; exact ball_mem_nhds _ ηpos)
    exact this
  filter_upwards [smoothτ,nearestNear,right,ζnear,τnear] with y h1 h2 h3 h4 h5
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt] at h5
  refine ⟨h1,h2,fun pos => ⟨(D.ζ y,D.τ y),⟨h4,pos,h5.2⟩,h3⟩,fun neg => ⟨(D.ζ y,D.τ y),⟨h4,h5.1,neg⟩,h3⟩⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_local_sides
