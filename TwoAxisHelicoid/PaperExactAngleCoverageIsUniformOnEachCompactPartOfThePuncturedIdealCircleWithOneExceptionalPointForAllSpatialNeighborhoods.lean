import TwoAxisHelicoid.PaperTwoMovingOmittedAngularMeridiansOfConnectedAsymptoticallyFullRoundCircleImagesCannotHaveDistinctLimits
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology
/-- The exceptional direction works simultaneously for a neighborhood basis in space and for every compact family of exact source angles disjoint from that direction. -/
theorem connected_local_angular_capture_gives_eventual_simultaneous_exact_coverage_of_every_compact_set_away_from_one_fixed_meridian
    {ι X:Type*}[TopologicalSpace X](l:Ultrafilter ι){r:ℝ}(rp:0<r)(x:X)
    (L:Set X→ι→Set ℂ)(mono:∀{U V:Set X},U⊆V→∀i,L U i⊆L V i)
    (capture:∀U∈𝓝 x,∃A:ι→Set ℂ,
      (∀ᶠ i in (l:Filter ι),IsPreconnected (A i) ∧ (∀y∈A i,‖y‖=r) ∧ A i⊆L U i) ∧
      ∀v:ℂ,‖v‖=r→∀V∈𝓝 v,∀ᶠ i in (l:Filter ι),((A i)∩V).Nonempty):
    ∃e:ℂ,‖e‖=r ∧ ∀U∈𝓝 x,∀K:Set ℂ,IsCompact K→(∀z∈K,‖z‖=r)→e∉K→∀ᶠ i in (l:Filter ι),K⊆L U i:=by
  classical
  let Bad:=fun z:ℂ=>∃U∈𝓝 x,∃p:ι→ℂ,Tendsto p (l:Filter ι) (𝓝 z) ∧ ∀ᶠ i in (l:Filter ι),‖p i‖=r ∧ p i∉L U i
  have badRad(z:ℂ)(bz:Bad z):‖z‖=r:=by
    obtain ⟨_,_,p,lim,absent⟩:=bz
    exact tendsto_nhds_unique lim.norm (tendsto_const_nhds.congr' (absent.mono fun _ h=>h.1.symm))
  have uniq{z y:ℂ}(b₁:Bad z)(b₂:Bad y):z=y:=by
    obtain ⟨U,Ux,p,zlim,pm⟩:=b₁
    obtain ⟨V,Vx,q,ylim,qm⟩:=b₂
    obtain ⟨A,info,full⟩:=capture (U∩V) (inter_mem Ux Vx)
    apply limits_of_two_moving_omitted_points_of_asymptotically_full_connected_round_circle_images_agree rp (info.mono fun _ h=>h.1) (info.mono fun _ h=>h.2.1) full zlim ylim
    filter_upwards [info,pm,qm] with i yes pno qno
    exact ⟨pno.1,qno.1,fun pa=>pno.2 (mono inter_subset_left i (yes.2.2 pa)),fun qa=>qno.2 (mono inter_subset_right i (yes.2.2 qa))⟩
  obtain ⟨e,en,single⟩:∃e:ℂ,‖e‖=r ∧ ∀z:ℂ,Bad z→z=e:=by
    by_cases existsBad:∃z:ℂ,Bad z
    · obtain ⟨z,bz⟩:=existsBad
      exact ⟨z,badRad _ bz,fun _ h=>uniq h bz⟩
    · exact ⟨(r:ℂ),by rw [Complex.norm_real,Real.norm_of_nonneg rp.le],fun z bz=>(existsBad ⟨z,bz⟩).elim⟩
  refine ⟨e,en,?_⟩
  intro U Ux K ck circle outsideK
  by_contra no
  have fails:∀ᶠ i in (l:Filter ι),∃z∈K,z∉L U i:=(Ultrafilter.eventually_not.mpr no).mono fun _ h=>not_subset.mp h
  let p:=fun i=>if h:∃z∈K,z∉L U i then h.choose else (0:ℂ)
  have actual:∀ᶠ i in (l:Filter ι),p i∈K ∧ p i∉L U i:=fails.mono fun i hi=>by dsimp only [p];rw [dite_eq_left hi];exact hi.choose_spec
  obtain ⟨z,zK,lim⟩:=ck.ultrafilter_le_nhds' (l.map p) (actual.mono fun _ h=>h.1)
  have bz:Bad z:=⟨U,Ux,p,lim,actual.mono (fun _ h=>⟨circle _ h.1,h.2⟩)⟩
  exact outsideK (single z bz ▸ zK)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.connected_local_angular_capture_gives_eventual_simultaneous_exact_coverage_of_every_compact_set_away_from_one_fixed_meridian
