import TwoAxisHelicoid.PaperEveryIsolatedExactComplexHeightPersistsInsideAnyChosenPhysicalCoordinateNeighborhoodUnderLocallyUniformHolomorphicPerturbationsIncludingMultipleRoots
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology
theorem a_holomorphic_exact_fiber_of_infinite_multiplicity_forces_eventually_arbitrarily_many_distinct_bounded_material_witnesses_under_locally_uniform_perturbations
    {ι:Type*}(L:Filter ι)(U:Set ℂ)(op:IsOpen U)(conn:IsPreconnected U)(F:ℂ→ℂ)(an:AnalyticOnNhd ℂ F U)
    (nconst:∃z∈U,∃w∈U,F z≠F w)(y:ℂ)(many:{z:ℂ|z∈U ∧ F z=y}.Infinite)
    (f:ι→ℂ→ℂ)(hf:∀ᶠ i in L,AnalyticOnNhd ℂ (f i) U)
    (converge:∀K:Set ℂ,IsCompact K → K⊆U → ∀ε>0,∀ᶠ i in L,∀z∈K,‖f i z-F z‖<ε)
    (size:ℂ→ℝ)(cs:ContinuousOn size U)(n:ℕ):∃B:ℝ,∀ᶠ i in L,
      ∃p:Fin n→ℂ,Injective p ∧ ∀j,p j∈U ∧ size (p j)<B ∧ f i (p j)=y:=by
  classical
  let A:={z:ℂ|z∈U ∧ F z=y}
  let q:ℕ↪A:=many.natEmbedding A
  let z(j:Fin n):ℂ:=(q j).val
  have iz:Injective z:=fun j k eq=>Fin.ext (q.injective (Subtype.ext eq))
  have zu(j:Fin n):z j∈U:=(q j).property.1
  have hit(j:Fin n):F (z j)=y:=(q j).property.2
  have allB:∀ᶠ B:ℝ in atTop,∀j:Fin n,size (z j)<B:=eventually_all.mpr (fun j=>eventually_gt_atTop _)
  obtain ⟨B,lb⟩:=allB.exists
  let V(j:Fin n):Set ℂ:={v|size v<B ∧ ∀k:Fin n,k ≠ j → dist v (z j)<dist v (z k)}
  have near(j:Fin n):V j∈𝓝 (z j):=by
    have sizeNear:=(((cs _ (zu j)).continuousAt (op.mem_nhds (zu j))).tendsto).eventually (Iio_mem_nhds (lb j))
    have dd:∀ᶠ v in 𝓝 (z j),∀k:Fin n,k ≠ j → dist v (z j)<dist v (z k):=by
      apply eventually_all.mpr
      intro k
      by_cases same:k=j
      · exact .of_forall fun _ ne=>False.elim (ne same)
      have d:dist (z j) (z j)<dist (z j) (z k):=by simpa only [dist_self] using dist_pos.mpr (iz.ne (Ne.symm same))
      have nearD:∀ᶠ v in 𝓝 (z j),dist v (z j)<dist v (z k):=(isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).mem_nhds d
      exact nearD.mono (fun v hv _=>hv)
    exact sizeNear.and dd
  have every(j:Fin n):∀ᶠ i in L,∃v∈V j∩U,f i v=y:=by
    have iso:∀ᶠ w in 𝓝[≠] (z j),F w≠y:=by
      by_contra no
      have often:∃ᶠ w in 𝓝[≠] (z j),F w=y:=by simpa only [Filter.not_eventually,not_not] using no
      have eq:=an.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_const (v:=y)) conn (zu j) often
      obtain ⟨v,hv,w,hw,ne⟩:=nconst
      exact ne ((eq hv).trans (eq hw).symm)
    exact every_actual_isolated_complex_height_survives_joint_locally_uniform_holomorphic_perturbations_in_each_of_its_original_neighborhoods L U op (z j) (zu j) F y (hit j) an iso f hf converge (near j)
  refine ⟨B,?_⟩
  filter_upwards [eventually_all.mpr every] with i good
  choose p mem eq using good
  refine ⟨p,?_,fun j=>⟨(mem j).2,(mem j).1.1,eq j⟩⟩
  intro j k same
  by_contra ne
  have a:dist (p j) (z j)<dist (p j) (z k):=(mem j).1.2 k (Ne.symm ne)
  have b:dist (p k) (z k)<dist (p k) (z j):=(mem k).1.2 j ne
  rw [same] at a
  exact a.not_ge b.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_holomorphic_exact_fiber_of_infinite_multiplicity_forces_eventually_arbitrarily_many_distinct_bounded_material_witnesses_under_locally_uniform_perturbations
