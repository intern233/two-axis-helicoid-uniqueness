import TwoAxisHelicoid.PaperAllAxisZerosInFarCircleCore
import TwoAxisHelicoid.PaperRawCompactCylinderGraphRigidity
import TwoAxisHelicoid.PaperRawImageUnitNormal
import TwoAxisHelicoid.RawPerpendicularAxis
import TwoAxisHelicoid.PeriodTorusComplexManifold
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology Manifold
noncomputable section

/-- On any original two-axis surface no sufficiently far cylinder about
the third axis contains an embedded graph making a complete turn in
the plane of the two given axes. The circle section itself is the only
geometric input to the contradiction. -/
theorem raw_no_far_closed_section_over_plane_of_axes (s:PaperSurface)
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position) :
    ∃ R:ℝ,0≤R ∧ ∀ r:ℝ,R<r → ∀ δ:C(sphere (0:ℂ) 1,s.image),
      ¬∀ w,spatialGraphProjection 0 2 (WithLp.ofLp (δ w:E3))=r • w.val := by
  classical
  have emb : IsEmbedding (coordinateToEuclidean ∘ s.position) :=
    surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let E:PuncturedPeriodTorus s.modelTorus ≃ₜ s.image := s.topologicalType.symm.trans emb.toHomeomorph
  let _ : T1Space (PeriodTorus s.modelTorus) := QuotientAddGroup.t1Space_iff.mpr s.modelTorus.isClosed_lattice
  let _ : CompactSpace (PeriodTorus s.modelTorus) := periodTorus_compactSpace _
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.image := E.surjective.connectedSpace E.continuous
  let P:=fun p:s.image => spatialGraphProjection 0 2 (WithLp.ofLp (p:E3))
  have cp : Continuous P := (spatialGraphProjection 0 2).continuous.comp
    (surfaceCartesianEquiv.continuous.comp continuous_subtype_val)
  let Z:=P ∘ E
  obtain ⟨a,ap,axis⟩:=third_axis_intersection_exactly_three s horizontal vertical
  let mark (t:ℝ) (ht:t=0 ∨ t=a ∨ t= -a) : s.image :=
    ⟨coordinateToEuclidean (![0,t,0]:Fin 3→ℝ),by
      obtain ⟨p,eq⟩:=(axis t).mpr ht
      exact ⟨p,congrArg coordinateToEuclidean eq⟩⟩
  let u:=mark 0 (Or.inl rfl)
  let v:=mark a (Or.inr (Or.inl rfl))
  let w:=mark (-a) (Or.inr (Or.inr rfl))
  have ua : P u=0 := rfl
  have va : P v=0 := rfl
  have finite : ({q | Z q=0}:Set _).Finite := by
    apply (Set.Finite.insert (E.symm u) ((Set.finite_singleton (E.symm w)).insert (E.symm v))).subset
    intro q hq
    let h:=(E q:E3) 1
    have coordinates : WithLp.ofLp (E q:E3)=![0,h,0] := by
      funext i
      fin_cases i
      · exact congrArg Complex.re hq
      · rfl
      · exact congrArg Complex.im hq
    obtain ⟨k,eq⟩:=(E q).property
    have kval : s.position k=![0,h,0] := (congrArg WithLp.ofLp eq).trans coordinates
    rcases (axis h).mp ⟨k,kval⟩ with pos|pos|pos
    · left;apply E.injective;rw [E.apply_symm_apply];apply Subtype.ext
      exact congrArg coordinateToEuclidean (pos ▸ coordinates)
    · right;left;apply E.injective;rw [E.apply_symm_apply];apply Subtype.ext
      exact congrArg coordinateToEuclidean (pos ▸ coordinates)
    · right;right;apply E.injective;rw [E.apply_symm_apply];apply Subtype.ext
      exact congrArg coordinateToEuclidean (pos ▸ coordinates)
  obtain ⟨R,Rp,cap⟩:=bounded_axis_zeros_inside_every_far_winding_circle (0:PeriodTorus s.modelTorus) Z
    (cp.comp E.continuous) finite
  refine ⟨R,Rp,?_⟩
  intro r far δ phase
  let σ:C(sphere (0:ℂ) 1,PuncturedPeriodTorus s.modelTorus):=⟨E.symm ∘ δ,E.symm.continuous.comp δ.continuous⟩
  have rep (z:sphere (0:ℂ) 1) : Z (σ z)=r • z.val := by
    change P (E (E.symm (δ z)))=_
    rw [E.apply_symm_apply]
    exact phase z
  obtain ⟨C,cc,zero,edge⟩:=cap _ far σ rep
  let K:=E.symm ⁻¹' C
  have kc : IsCompact K:=E.symm.isProperMap.isCompact_preimage cc
  have contained (x:s.image) (hx:P x=0) : x∈K := by
    apply interior_subset (zero (E.symm x) ?_)
    change P (E (E.symm x))=0
    rw [E.apply_symm_apply];exact hx
  have boundary (p:s.image) (hp:p∈frontier K) : ∃ z,δ z=p := by
    have rem : E.symm p∈frontier C := by
      change p∈E.symm ⁻¹' frontier C
      rwa [E.symm.isOpenMap.preimage_frontier_eq_frontier_preimage E.symm.continuous]
    obtain ⟨z,eq⟩:=edge rem
    exact ⟨z,E.symm.injective eq⟩
  have hM:IsEmbeddedMinimalPuncturedTorus s.image:=⟨s,rfl⟩
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal hM
  have outside : ∃ x:s.image,x∉K := by
    by_contra! failed
    obtain ⟨p,_,big⟩:=kc.exists_isMaxOn ⟨u,contained _ ua⟩ cp.norm.continuousOn
    exact raw_plane_radius_no_local_max hM normal p (Eventually.of_forall fun q => big (failed q))
  have inject:=raw_compact_circle_graph_projection_injective hM normal kc outside r (by
    intro p pk
    obtain ⟨z,rfl⟩:=boundary p pk
    rw [phase,norm_smul,Real.norm_of_nonneg (Rp.trans_lt far).le,mem_sphere_zero_iff_norm.mp z.property,mul_one]) (by
    intro p pk q qk equal
    obtain ⟨x,rfl⟩:=boundary p pk
    obtain ⟨y,rfl⟩:=boundary q qk
    change P (δ x)=P (δ y) at equal
    rw [show P (δ x)=_ from phase x,show P (δ y)=_ from phase y] at equal
    exact congrArg δ (Subtype.ext ((smul_right_injective ℂ (Rp.trans_lt far).ne') equal)))
  have impossible:=inject (contained u ua) (contained v va) (ua.trans va.symm)
  exact ap.ne (congrArg (fun p:s.image => (p:E3) 1) impossible)
end
end TwoAxisHelicoid.Paper
