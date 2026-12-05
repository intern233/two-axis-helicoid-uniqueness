import TwoAxisHelicoid.PaperEveryClosedSpatialSetLocallyFilledByGenuineMinimalDisksAttainsItsBoundedBelowAffineHeightAndAnIsolatedSupportingBoundaryContactIsImpossible
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Complex
open scoped RealInnerProductSpace Topology ContDiff

private theorem an_affine_plane_has_genuine_local_physical_minimal_plaques {n:E3}(un:‖n‖=1)(h:ℝ):
    HasLocalPhysicalMinimalPlaques {x:E3|inner ℝ n x=h} := by
  intro x hx
  let J:=concentrationPlaneInclusion un
  let X:=fun u:ℂ=>x+J u
  have an:AnalyticAt ℂ (id:ℂ→ℂ) 0:=analyticAt_id
  have harm:HarmonicAt X 0:=(harmonicAt_const x).add (an.harmonicAt.comp_CLM J)
  have der:fderiv ℝ X 0=J:=((J.hasFDerivAt (x:=0)).const_add x).fderiv
  have innerJ(u v:ℂ):inner ℝ (J u) (J v)=inner ℝ u v:=(normalReferencePlaneCoordinates un).inner_map_map u v
  have inj:Injective J:=fun u v eq=>(normalReferencePlaneCoordinates un).injective (Subtype.ext eq)
  refine ⟨X,0,by simp [X],Eventually.of_forall ?_,harm,?_,by rw [der];exact inj⟩
  · intro u
    change inner ℝ n (x+J u)=h
    have per:inner ℝ (J u) n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates un) u).property
    rw [inner_add_right,real_inner_comm (J u) n,per,add_zero];exact hx
  · rw [der,innerJ,(concentrationPlaneProjection_properties un).2.2.2,(concentrationPlaneProjection_properties un).2.2.2]
    simp

/-- A plane cap above a chosen interior point allows the global halfspace
minimum principle to be applied even if the original slab accumulates on
its other face. -/
theorem a_minimal_slab_relatively_closed_at_its_interior_heights_and_without_any_global_lower_height_minimum_has_regular_contact_along_its_lower_face
    {K:Set E3}(pl:HasLocalPhysicalMinimalPlaques K)(ne:K.Nonempty)
    (p n:E3)(unit:‖n‖=1){upper:ℝ}:
    let H:=fun x:E3=>inner ℝ n x
    (∀x∈K,H x∈Ioo (H p) upper) →
    (∀x∈closure K,H x∈Ioo (H p) upper → x∈K) →
    (¬∃x∈K,∀y∈K,H x≤H y) →
    ∃z∈closure K,H z=H p ∧ z≠p := by
  intro H slab fill nom
  obtain ⟨x,xk⟩:=ne
  let c:=(H x+upper)/2
  have xc:H x<c:=by dsimp only [c];linarith only [(slab x xk).2]
  have ct:c<upper:=by dsimp only [c];linarith only [(slab x xk).2]
  have pc:H p<c:=(slab x xk).1.trans xc
  let V: Set E3:={y|y∈K ∧ H y≤c} ∪ {y|H y=c}
  have ch:Continuous H:=continuous_const.inner continuous_id
  have cp:IsClosed {y:E3|H y=c}:=isClosed_eq ch continuous_const
  have upperV:closure V⊆{y:E3|H y≤c}:=closure_minimal (fun _ hy=>hy.elim And.right Eq.le) (isClosed_le ch continuous_const)
  have positive:∀y∈V,H p<H y:=by
    intro y hy
    rcases hy with k|level
    · exact (slab y k.1).1
    · change H y=c at level;rwa [level]
  have lowerV:closure V⊆{y:E3|H p≤H y}:=closure_minimal (fun y hy=>(positive y hy).le) (isClosed_le continuous_const ch)
  have fromK(y:E3)(yc:y∈closure V)(below:H y<c):y∈closure K:=by
    change y∈closure ({v:E3|v∈K ∧ H v≤c}∪{v:E3|H v=c}) at yc
    rw [closure_union,cp.closure_eq] at yc
    exact yc.elim (fun mem=>closure_mono (fun _ k=>k.1) mem) (fun eq=>(below.ne eq).elim)
  have plane:=an_affine_plane_has_genuine_local_physical_minimal_plaques unit c
  have cap:HasLocalPhysicalMinimalPlaques V:=by
    intro y ym
    by_cases eq:H y=c
    · obtain ⟨X,z,g,near,geom⟩:=plane y eq
      exact ⟨X,z,g,near.mono (fun _ hz=>Or.inr hz),geom⟩
    have low:H y<c:=lt_of_le_of_ne (upperV (subset_closure ym)) eq
    have inK:=fill y (fromK y (subset_closure ym) low) ⟨positive y ym,low.trans ct⟩
    obtain ⟨X,z,g,near,geom⟩:=pl y inK
    have tend:Tendsto (fun w=>H (X w)) (𝓝 z) (𝓝 (H y)):=g ▸ ch.continuousAt.tendsto.comp geom.1.1.continuousAt.tendsto
    exact ⟨X,z,g,(near.and (tend.eventually_lt_const low)).mono (fun _ h=>Or.inl ⟨h.1,h.2.le⟩),geom⟩
  by_contra missing
  have atp(y:E3)(yc:y∈closure V)(out:y∉V):y=p:=by
    have ly:H y<c:=lt_of_le_of_ne (upperV yc) (fun eq=>out (Or.inr eq))
    have cx:=fromK y yc ly
    have low:H p≤H y:=lowerV yc
    have eq:H y=H p:=le_antisymm (le_of_not_gt (fun pos=>out (Or.inl ⟨fill y cx ⟨pos,ly.trans ct⟩,ly.le⟩))) low
    by_contra neq
    exact missing ⟨y,cx,eq,neq⟩
  have closed:IsClosed V:=by
    apply isClosed_of_closure_subset
    intro y yc
    by_contra out
    have eq:=atp y yc out
    subst y
    obtain ⟨u,um,un,_,uo⟩:=cap.a_strict_supporting_plane_contact_cannot_be_an_isolated_boundary_point unit positive yc 1 zero_lt_one
    exact un (atp u um uo)
  obtain ⟨z,zm,minimal⟩:=cap.a_nonempty_closed_minimal_set_attains_each_affine_height_bounded_from_below closed
    ⟨x,Or.inl ⟨xk,xc.le⟩⟩ unit (H p) (fun y ym=>(positive y ym).le)
  have below:H z<c:=(minimal x (Or.inl ⟨xk,xc.le⟩)).trans_lt xc
  have zk:=fill z (fromK z (subset_closure zm) below) ⟨positive z zm,below.trans ct⟩
  apply nom ⟨z,zk,?_⟩
  intro y yk
  by_cases low:H y≤c
  · exact minimal y (Or.inl ⟨yk,low⟩)
  · exact below.le.trans (le_of_not_ge low)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_minimal_slab_relatively_closed_at_its_interior_heights_and_without_any_global_lower_height_minimum_has_regular_contact_along_its_lower_face
