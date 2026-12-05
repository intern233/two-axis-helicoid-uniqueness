import TwoAxisHelicoid.PaperOnEveryGenuineIntermediateZoomAtAFirstMergerWithNoPositiveSecondaryUnitSingularityEveryPositiveLeafHasNonconstantHeightAndOnlyOriginSingularAccumulation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- In a gap between two true concentration heights of a genuine original
zoom, every intermediate leaf stays in that one slab. Its only possible
singular accumulations are the two actual punctures on its faces. -/
theorem every_true_secondary_leaf_through_an_open_gap_between_actual_singular_heights_has_nonconstant_height_and_only_the_two_face_punctures_as_possible_singular_accumulations
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (c:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (c i))
    let b:=fun i=>a i/t i
    let S:=secondaryMaterialSingularSet s c a t D.l
    let L:=secondaryMaterialTrace s c b D.l
    let A:=trueSecondaryLeafAtlas s c a t D.l D.finer D.marks.positive tp
    let H:=fun v:E3=>inner ℝ n v
    Tendsto o (D.l:Filter ℕ) (𝓝 w) →
    Tendsto (fun i=>t i*surfaceCurvatureScale (fun v=>a i • s.position v) (c i)) (D.l:Filter ℕ) atTop →
    ∀p∈S,∀q∈S,(∀z∈S,H z∉Ioo (H p) (H q)) → ∀x∈L,H x∈Ioo (H p) (H q) →
      x∉S ∧ (∀v∈A.leaf x,H v∈Ioo (H p) (H q)) ∧ (¬∃d:ℝ,∀v∈A.leaf x,H v=d) ∧
      closure (A.leaf x)∩S⊆{p,q}:=by
  intro o b S L A H here hot p ps q qs gap x xl xi
  have xr:x∈L\S:=⟨xl,fun sx=>gap x sx xi⟩
  have classify:=every_actual_centered_disk_of_a_concentrating_intermediate_first_merger_zoom_is_horizontal_at_a_singular_height_or_lies_in_one_regular_gap_crossing_every_affine_direction_locally D nz wh flat normal c tp tz here hot
  have reach (v v':E3)(rel:A.leafRel v v'):H v∈Ioo (H p) (H q) ↔ H v'∈Ioo (H p) (H q):=by
    induction rel with
    | rel u w step =>
      obtain ⟨hu,_,r,_,rb,_,z,iz,val⟩:=step
      let P:=A.patches u hu
      let G:=P.disk
      let X:=fun j=>coordinateToEuclidean (G.position j)
      let v:=P.reparam z
      have vz:v∈ball (0:ℂ) G.radius:=P.maps (ball_subset_ball rb iz)
      have id:X v=w:=val
      have at0:X 0=u:=P.atCenter
      have z0:(0:ℂ)∈ball (0:ℂ) G.radius:=mem_ball_self G.positive
      rw [←at0,←id]
      rcases classify G with ⟨y,_,constant⟩|⟨side,_⟩
      · rw [show H (X 0)=H y from constant _ z0,show H (X v)=H y from constant _ vz]
      · change (H p<H (X 0) ∧ H (X 0)<H q) ↔ (H p<H (X v) ∧ H (X v)<H q)
        rcases side p ps with below|above
        · exact iff_of_false (fun h=>(below _ z0).not_gt h.1) (fun h=>(below _ vz).not_gt h.1)
        · rcases side q qs with lower|higher
          · exact iff_of_true ⟨above _ z0,lower _ z0⟩ ⟨above _ vz,lower _ vz⟩
          · exact iff_of_false (fun h=>(higher _ z0).not_gt h.2) (fun h=>(higher _ vz).not_gt h.2)
    | refl _=>exact Iff.rfl
    | symm _ _ _ ih=>exact ih.symm
    | trans _ _ _ _ _ ih ih'=>exact ih.trans ih'
  have side(v:E3)(hv:v∈A.leaf x):H v∈Ioo (H p) (H q):=(reach x v hv).mp xi
  refine ⟨xr.2,side,?_,?_⟩
  · rintro ⟨d,constant⟩
    let P:=A.patches x xr
    obtain ⟨r,rp,_,_,part⟩:=A.leaf_contains_patch_nbhd xr (A.mem_leaf_self x) P
    have base:(0:ℂ)∈ball (0:ℂ) P.disk.radius:=mem_ball_self P.disk.positive
    rcases classify P.disk with ⟨z,zs,stays⟩|⟨_,cross⟩
    · have height:H x=H z:=P.atCenter ▸ stays 0 base
      exact gap z zs (height ▸ xi)
    · let V:=P.reparam.symm ⁻¹' ball (0:ℂ) r
      have Vn:V∈𝓝 (0:ℂ):=P.reparam.symm.continuous.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using Metric.ball_mem_nhds (0:ℂ) rp)
      obtain ⟨_,_,v,inside,_,raised⟩:=cross 0 base V Vn n flat.1
      have belongs:coordinateToEuclidean (P.disk.position v)∈A.leaf x:=by
        have id:=(part (P.reparam.symm v) inside.1).1
        simpa only [SecondaryRegularPatch.position,Function.comp_apply,P.reparam.apply_symm_apply] using id
      exact raised.ne' (show H (coordinateToEuclidean (P.disk.position v))=H (coordinateToEuclidean (P.disk.position 0)) by rw [P.atCenter,constant _ belongs,constant x (A.mem_leaf_self x)])
  · have hc:Continuous H:=continuous_const.inner continuous_id
    have within:closure (A.leaf x)⊆H ⁻¹' Icc (H p) (H q):=closure_minimal (fun v hv=>⟨(side v hv).1.le,(side v hv).2.le⟩) (isClosed_Icc.preimage hc)
    obtain ⟨γ,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
    have inj:=(graph D nz wh flat normal (Eventually.of_forall tp) tz here).2.2.1
    have same{v u:E3}(vs:v∈S)(us:u∈S)(eq:H v=H u):v=u:=inj vs us (by simpa only [H,real_inner_comm n v,real_inner_comm n u] using eq)
    intro z hz
    have bound:=within hz.1
    by_cases lo:H z=H p
    · exact Or.inl (same hz.2 ps lo)
    · have hi:H z=H q:=by by_contra h;exact gap z hz.2 ⟨lt_of_le_of_ne bound.1 (Ne.symm lo),lt_of_le_of_ne bound.2 h⟩
      exact Or.inr (same hz.2 qs hi)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_secondary_leaf_through_an_open_gap_between_actual_singular_heights_has_nonconstant_height_and_only_the_two_face_punctures_as_possible_singular_accumulations
