import TwoAxisHelicoid.PaperBothOriginalAxisRaysMatchActualHalfPlaneSheetsAcrossTheirEntireCommonMaterialEdges
import TwoAxisHelicoid.PaperBothRealPolarSeamsBelongToTheInteriorsOfTwoFullActualFiniteNodalCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric InnerProductSpace Complex Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- Under off-axis flattening about a true axis, the *whole* sufficiently
distant zero-height plane of the actual two-axis surface, including both
true straight material rays, is covered by the interiors of finitely many
genuine injective charts with finite positive and negative nodal counts. -/
theorem the_entire_distant_zero_plane_including_both_true_axis_rays_has_a_finite_open_material_polar_cover
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    let Q:=fun p=>fixedNormalProjection m (X p)
    let H:=fun p=>inner ℝ m (X p)
    (∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,R≤‖X p‖→κ≤‖‖X p‖⁻¹ • X p-inner ℝ (‖X p‖⁻¹ • X p) m • m‖→‖N (X p)-m‖<ε ∨ ‖N (X p)+m‖<ε)→
    ∃L:ℝ,0<L ∧ ∀B≥L,let W:=openMaterialPolarStrip B
      ∃(n:ℕ)(G:(Bool×Fin n)⊕Bool→C(unitInterval×Ici B,s.carrier)),
      (∀i,InjOn (G i) W) ∧ (∀i w,w∈W→(w.2:ℝ)≤‖Q (G i w)‖) ∧
      (∀i,let plus:={v|0<H (G i v)}∩W;let minus:={v|H (G i v)<0}∩W
          (connectedComponentIn plus '' plus).Finite ∧ (connectedComponentIn minus '' minus).Finite) ∧
      ∀p:s.carrier,B<‖X p‖→H p=0→∃i,p∈(G i) '' W:=by
  intro X Q H tilt
  obtain ⟨u,P,β,_,line,iso,_,b0,b1,geom,A,ap,make⟩:=
    every_large_true_central_plane_has_a_finite_signed_polar_cover_with_finite_interior_nodal_domains s normal horizontal vertical axis mu tilt
  obtain ⟨R,_,select⟩:=both_true_axis_rays_select_exactly_matching_edges_of_the_two_physical_polar_families s normal mu tilt
  have un:‖u‖=1:=b0 ▸ (geom 0).1
  have perp:inner ℝ m u=0:=b0 ▸ (geom 0).2.1
  have pu:P u=1:=by rw [←b0,(geom 0).2.2];simp
  have emb:Injective X:=surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective
  refine ⟨max A R,ap.trans_le (le_max_left _ _),?_⟩
  intro B bound W
  have ab:A≤B:=(le_max_left _ _).trans bound
  have bp:0<B:=ap.trans_le ab
  obtain ⟨n,g,inj,proj,counts,cover⟩:=make B ab
  have edges:=select B ((le_max_right _ _).trans bound) u β un perp line b0 b1 g proj cover
  obtain ⟨G,gdata⟩:=Classical.axiomOfChoice (both_real_seams_of_a_genuine_signed_semicircular_system_are_covered_by_two_full_finite_nodal_material_charts
    X Q emb m u perp P β (fun t=>⟨(geom t).1,(geom t).2.2⟩) bp g inj proj edges counts)
  let j:=Sum.elim (fun i:Bool×Fin n=>g i.1 i.2) G
  refine ⟨n,j,?_,?_,?_,?_⟩
  · rintro (⟨b,i⟩|b)
    · exact (inj b i).injOn
    · exact (gdata b).1
  · rintro (⟨b,i⟩|b) w hw
    · change (w.2:ℝ)≤‖Q (g b i (w.1,w.2))‖
      have eq:Q (g b i (w.1,w.2))=(if b then -((w.2:ℝ) • β w.1) else (w.2:ℝ) • β w.1):=proj _ _ _ _
      rw [eq];split <;> simp [norm_smul,(geom w.1).1,Real.norm_of_nonneg (bp.le.trans w.2.property)]
    · exact (gdata b).2.2.1 w hw
  · rintro (⟨b,i⟩|b)
    · exact counts b i
    · exact (gdata b).2.1
  · intro p big zero
    let r:Ici B:=⟨‖X p‖,big.le⟩
    have fix:Q p=X p:=by
      change fixedNormalProjection m (X p)=_
      rw [fixedNormalProjection_apply,projectedTangentVelocity,show inner ℝ (X p) m=0 by rw [real_inner_comm];exact zero,zero_smul,sub_zero]
    by_cases real:(P (X p)).im=0
    · rcases a_real_projected_zero_height_point_is_on_the_positive_or_negative_transverse_ray P iso perp pu (X p) zero real with pos|neg
      · exact ⟨Sum.inr true,(gdata true).2.2.2 r big p pos⟩
      · exact ⟨Sum.inr false,(gdata false).2.2.2 r big p (by simpa only [Bool.false_eq_true,ite_false,smul_neg] using neg)⟩
    · obtain ⟨t,up,lo,split⟩:=any_off_axis_central_plane_point_has_a_genuine_interior_polar_parameter_on_its_signed_physical_half_plane P iso β (fun z=>(geom z).2) (X p) zero real
      rcases split with ⟨_,pos⟩|⟨_,neg⟩
      · obtain ⟨i,hit⟩:=cover false t r p zero (fix.trans pos)
        exact ⟨Sum.inl (false,i),(t,r),⟨up,lo,big⟩,hit⟩
      · obtain ⟨i,hit⟩:=cover true t r p zero (fix.trans neg)
        exact ⟨Sum.inl (true,i),(t,r),⟨up,lo,big⟩,hit⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_distant_zero_plane_including_both_true_axis_rays_has_a_finite_open_material_polar_cover
