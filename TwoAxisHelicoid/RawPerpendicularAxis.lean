import TwoAxisHelicoid.ThirdAxisInvariantDisk
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
import TwoAxisHelicoid.AntiholomorphicComposition

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology TopologicalSpace Filter
open scoped ContDiff Manifold

/-- A complete embedded punctured-torus minimal surface containing the two coordinate
lines has precisely one perpendicular-axis point in each of the two complementary disks. -/
theorem third_axis_one_point_per_disk (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ) ∈ range s.position) :
    ∃ (p q : s.carrier), p ∈ s.axisComplement ∧ q ∈ s.axisComplement ∧
      Disjoint (connectedComponentIn s.axisComplement p) (connectedComponentIn s.axisComplement q) ∧
      s.axisComplement = connectedComponentIn s.axisComplement p ∪ connectedComponentIn s.axisComplement q ∧
      (∃! x, x ∈ connectedComponentIn s.axisComplement p ∧ s.position x 0 = 0 ∧ s.position x 2 = 0) ∧
      (∃! x, x ∈ connectedComponentIn s.axisComplement q ∧ s.position x 0 = 0 ∧ s.position x 2 = 0) := by
  classical
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  let _ : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨S, man, charts⟩ := punctured_torus_minimal_induced_harmonic_atlas
    s.topologicalType s.smooth s.immersion s.minimal
  let _ : ChartedSpace ℂ s.carrier := S
  let _ : IsManifold 𝓘(ℂ,ℂ) ω s.carrier := man
  obtain ⟨p,q,f,g,hp,hq,disj,cover,diskP,diskQ,_,_,fmove,gmove,_,_,pres⟩ :=
    paper_axis_component_halfTurn_actions s horizontal vertical
  obtain ⟨f',fa,_,fm'⟩ := horizontal_schwarz_on_original_surface s.closedEmbedding charts horizontal
  obtain ⟨g',ga,_,gm'⟩ := vertical_schwarz_on_original_surface s.closedEmbedding charts vertical
  have ef : (f : s.carrier → s.carrier) = f' := funext fun x =>
    s.closedEmbedding.injective ((fmove x).trans (fm' x).symm)
  have eg : (g : s.carrier → s.carrier) = g' := funext fun x =>
    s.closedEmbedding.injective ((gmove x).trans (gm' x).symm)
  let J : s.carrier ≃ₜ s.carrier := g.trans f
  have hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J := by
    change ContMDiff _ _ _ ((f : s.carrier → s.carrier) ∘ (g : s.carrier → s.carrier))
    rw [ef,eg]
    exact fa.comp_contMDiff ga f'.continuous g'.continuous
  have action (x : s.carrier) : s.position (J x) = halfTurnY (s.position x) := by
    change s.position (f (g x)) = _
    rw [fmove,gmove]
    ext j; fin_cases j <;> simp [halfTurnY,halfTurnX,halfTurnZ]
  have inv : Involutive J := by
    intro x
    apply s.closedEmbedding.injective
    rw [action,action]
    ext j; fin_cases j <;> simp [halfTurnY]
  have fix (x : s.carrier) : J x = x ↔ s.position x 0 = 0 ∧ s.position x 2 = 0 := by
    constructor
    · intro e
      have h := (action x).symm.trans (congrArg s.position e)
      have u := congrFun h 0
      have v := congrFun h 2
      change -(s.position x 0) = s.position x 0 at u
      change -(s.position x 2) = s.position x 2 at v
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨u,v⟩
      apply s.closedEmbedding.injective
      rw [action]
      ext j; fin_cases j <;> simp [halfTurnY,u,v]
  have each (b : s.carrier) (hb : b ∈ s.axisComplement)
      (disk : Nonempty (connectedComponentIn s.axisComplement b ≃ₜ complexUnitDisk)) :
      ∃! x, x ∈ connectedComponentIn s.axisComplement b ∧ s.position x 0 = 0 ∧ s.position x 2 = 0 := by
    let U : Opens s.carrier := ⟨connectedComponentIn s.axisComplement b, s.axisComplement_isOpen.connectedComponentIn⟩
    have hbU : b ∈ (U : Set s.carrier) := mem_connectedComponentIn hb
    have keep (x : s.carrier) (hx : x ∈ (U : Set s.carrier)) : J x ∈ (U : Set s.carrier) := by
      have hx' : x ∈ s.axisComplement := connectedComponentIn_subset _ _ hx
      have eq := connectedComponentIn_eq hx
      change J x ∈ connectedComponentIn s.axisComplement b
      rw [eq]
      exact pres x hx'
    obtain ⟨d⟩ := disk
    have top : Nonempty (U ≃ₜ ℂ) := ⟨d.trans (Homeomorph.unitBall (E := ℂ)).symm⟩
    have nontriv : ∃ x ∈ (U : Set s.carrier), J x ≠ x := by
      by_contra! all
      have const (x : s.carrier) (hx : x ∈ (U : Set s.carrier)) : s.position x 0 = 0 :=
        ((fix x).mp (all x hx)).1
      apply paper_coordinate_no_local_max s 0 b
      filter_upwards [U.isOpen.mem_nhds hbU] with x hx
      exact le_of_eq ((const x hx).trans (const b hbU).symm)
    obtain ⟨a, ⟨ha,fa⟩,uniq⟩ := third_axis_invariant_disk_unique_fixed_point J inv hol U keep top nontriv
    exact ⟨a,⟨ha,(fix a).mp fa⟩,fun x h => uniq x ⟨h.1,(fix x).mpr h.2⟩⟩
  exact ⟨p,q,hp,hq,disj,cover,each p hp diskP,each q hq diskQ⟩

/-- In the normalized coordinates the perpendicular line meets the surface exactly
at the origin and at one pair of opposite nonzero points. The three points are
distinct because the positive ordinate is strictly positive. -/
theorem third_axis_intersection_exactly_three (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ) ∈ range s.position) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ,
      (![0,t,0] : Fin 3 → ℝ) ∈ range s.position ↔ t = 0 ∨ t = a ∨ t = -a := by
  classical
  obtain ⟨p,q,_,_,_,cover,⟨u,⟨hu,hu0,hu2⟩,uu⟩,⟨v,⟨hv,hv0,hv2⟩,uv⟩⟩ :=
    third_axis_one_point_per_disk s horizontal vertical
  let c := s.position u 1
  let d := s.position v 1
  have form (x : s.carrier) (x0 : s.position x 0 = 0) (x2 : s.position x 2 = 0) :
      s.position x = ![0,s.position x 1,0] := by
    ext j; fin_cases j <;> simp [x0,x2]
  have uform : s.position u = ![0,c,0] := form u hu0 hu2
  have vform : s.position v = ![0,d,0] := form v hv0 hv2
  have cne : c ≠ 0 := by
    intro hz
    have out : u ∈ s.axisComplement := connectedComponentIn_subset _ _ hu
    exact out.1 ⟨hz,hu2⟩
  have origin : (![0,0,0] : Fin 3 → ℝ) ∈ range s.position := horizontal 0
  have represented (t : ℝ) : (![0,t,0] : Fin 3 → ℝ) ∈ range s.position ↔ t = 0 ∨ t = c ∨ t = d := by
    constructor
    · rintro ⟨x,hx⟩
      by_cases h : t = 0
      · exact Or.inl h
      right
      have x0 : s.position x 0 = 0 := by rw [hx]; rfl
      have x1 : s.position x 1 = t := by rw [hx]; rfl
      have x2 : s.position x 2 = 0 := by rw [hx]; rfl
      have out : x ∈ s.axisComplement :=
        ⟨fun h1 => h (x1.symm.trans h1.1),fun h1 => h (x1.symm.trans h1.2)⟩
      rw [cover] at out
      rcases out with inP|inQ
      · obtain rfl := uu x ⟨inP,x0,x2⟩
        exact Or.inl x1.symm
      · obtain rfl := uv x ⟨inQ,x0,x2⟩
        exact Or.inr x1.symm
    · rintro (rfl | rfl | rfl)
      · exact origin
      · exact ⟨u,uform⟩
      · exact ⟨v,vform⟩
  obtain ⟨_,_,f,_,_,_,_,_,_,_,_,_,fmove,_,_,_,_⟩ :=
    paper_axis_component_halfTurn_actions s horizontal vertical
  have reflected : (![0,-c,0] : Fin 3 → ℝ) ∈ range s.position := by
    refine ⟨f u,?_⟩
    rw [fmove,uform]
    ext j; fin_cases j <;> simp [halfTurnX]
  have op : -c = d := by
    rcases (represented (-c)).mp reflected with e|e|e
    · exact (cne (neg_eq_zero.mp e)).elim
    · exact (cne (by linarith)).elim
    · exact e
  have all (t : ℝ) : (![0,t,0] : Fin 3 → ℝ) ∈ range s.position ↔
      t = 0 ∨ t = c ∨ t = -c := by simpa only [op] using represented t
  rcases lt_or_gt_of_ne cne with cn|cp
  · refine ⟨-c,neg_pos.mpr cn,fun t => ?_⟩
    rw [all,neg_neg]
    tauto
  · exact ⟨c,cp,all⟩

end TwoAxisHelicoid.Paper
