import TwoAxisHelicoid.ProvedPlanarSchoenflies
import TwoAxisHelicoid.Vendor.Schoenflies.Concatenate

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

/-- Any nondegenerate segment of an actual embedded real line is a
simple compact arc. The arc is chosen using the actual parameters. -/
theorem embedded_plane_line_connects_by_arc
    (ξ : ℝ → Schoenflies.Plane) (continuous : Continuous ξ) (injective : Injective ξ)
    (p q : Schoenflies.Plane) (presentP : p∈range ξ) (presentQ : q∈range ξ) (distinct : p≠q) :
    ∃ A : Set Schoenflies.Plane, Schoenflies.IsArcBetween A p q ∧ A⊆range ξ := by
  obtain ⟨a,rfl⟩ := presentP
  obtain ⟨b,rfl⟩ := presentQ
  have difference : b-a≠0 := sub_ne_zero.mpr (fun h => distinct (congrArg ξ h.symm))
  let f : ℝ → Schoenflies.Plane := fun t => ξ (a+t*(b-a))
  refine ⟨f '' Icc 0 1,⟨f,(continuous.comp (by fun_prop)).continuousOn,?_,rfl,?_,?_⟩,?_⟩
  · intro r _ t _ equal
    exact (mul_right_cancel₀ difference) (add_left_cancel (injective equal))
  · simp [f]
  · simp [f]
  · rintro _ ⟨t,_,rfl⟩
    exact mem_range_self _

/-- Four actual arcs with the incidence pattern of a quadrilateral give
an actual Jordan curve, by gluing two simple arcs. -/
theorem four_arcs_form_jordan
    (A B C D : Set Schoenflies.Plane) (p q r s : Schoenflies.Plane)
    (arcA : Schoenflies.IsArcBetween A p q) (arcB : Schoenflies.IsArcBetween B q r)
    (arcC : Schoenflies.IsArcBetween C r s) (arcD : Schoenflies.IsArcBetween D s p)
    (AB : ∀ z∈A, z∈B → z=q) (BC : ∀ z∈B, z∈C → z=r)
    (CD : ∀ z∈C, z∈D → z=s) (DA : ∀ z∈D, z∈A → z=p)
    (AC : Disjoint A C) (BD : Disjoint B D) :
    Schoenflies.IsJordanCurve ((A∪B)∪(C∪D)) := by
  apply Schoenflies.IsJordanCurve.of_two_arcs (arcA.concatenate arcB AB)
    (arcC.concatenate arcD CD)
  intro z hz hw
  rcases hz with ha|hb <;> rcases hw with hc|hd
  · exact (Set.disjoint_left.mp AC ha hc).elim
  · exact Or.inl (DA z hd ha)
  · exact Or.inr (BC z hb hc)
  · exact (Set.disjoint_left.mp BD hb hd).elim

/-- Four actual lines, each pair from opposite families meeting once,
contain an actual compact Jordan quadrilateral. No cell structure is
assumed in the hypotheses. -/
theorem four_crossing_plane_lines_contain_jordan
    (f₀ f₁ g₀ g₁ : ℝ → Schoenflies.Plane)
    (cf₀ : Continuous f₀) (cf₁ : Continuous f₁) (cg₀ : Continuous g₀) (cg₁ : Continuous g₁)
    (if₀ : Injective f₀) (if₁ : Injective f₁) (ig₀ : Injective g₀) (ig₁ : Injective g₁)
    (disjointF : Disjoint (range f₀) (range f₁)) (disjointG : Disjoint (range g₀) (range g₁))
    (cross₀₀ : ∃! z, z∈range f₀ ∧ z∈range g₀)
    (cross₀₁ : ∃! z, z∈range f₀ ∧ z∈range g₁)
    (cross₁₀ : ∃! z, z∈range f₁ ∧ z∈range g₀)
    (cross₁₁ : ∃! z, z∈range f₁ ∧ z∈range g₁) :
    ∃ A B C D : Set Schoenflies.Plane,
      A⊆range f₀ ∧ B⊆range g₁ ∧ C⊆range f₁ ∧ D⊆range g₀ ∧
      Schoenflies.IsJordanCurve ((A∪B)∪(C∪D)) ∧
      (A∩D).Nonempty ∧ (A∩B).Nonempty ∧ (C∩D).Nonempty ∧ (C∩B).Nonempty := by
  obtain ⟨p,hp,up⟩ := cross₀₀
  obtain ⟨q,hq,uq⟩ := cross₀₁
  obtain ⟨s,hs,us⟩ := cross₁₀
  obtain ⟨r,hr,ur⟩ := cross₁₁
  have pq : p≠q := fun eq => Set.disjoint_left.mp disjointG hp.2 (eq ▸ hq.2)
  have qr : q≠r := fun eq => Set.disjoint_left.mp disjointF hq.1 (eq ▸ hr.1)
  have rs : r≠s := fun eq => Set.disjoint_left.mp disjointG hs.2 (eq ▸ hr.2)
  have sp : s≠p := fun eq => Set.disjoint_left.mp disjointF hp.1 (eq ▸ hs.1)
  obtain ⟨A,arcA,subA⟩ := embedded_plane_line_connects_by_arc f₀ cf₀ if₀ p q hp.1 hq.1 pq
  obtain ⟨B,arcB,subB⟩ := embedded_plane_line_connects_by_arc g₁ cg₁ ig₁ q r hq.2 hr.2 qr
  obtain ⟨C,arcC,subC⟩ := embedded_plane_line_connects_by_arc f₁ cf₁ if₁ r s hr.1 hs.1 rs
  obtain ⟨D,arcD,subD⟩ := embedded_plane_line_connects_by_arc g₀ cg₀ ig₀ s p hs.2 hp.2 sp
  refine ⟨A,B,C,D,subA,subB,subC,subD,?_,
    ⟨p,arcA.left_mem,arcD.right_mem⟩,⟨q,arcA.right_mem,arcB.left_mem⟩,
    ⟨s,arcC.right_mem,arcD.left_mem⟩,⟨r,arcC.left_mem,arcB.right_mem⟩⟩
  exact four_arcs_form_jordan A B C D p q r s arcA arcB arcC arcD
    (fun z ha hb => uq z ⟨subA ha,subB hb⟩)
    (fun z hb hc => ur z ⟨subC hc,subB hb⟩)
    (fun z hc hd => us z ⟨subC hc,subD hd⟩)
    (fun z hd ha => up z ⟨subA ha,subD hd⟩)
    (disjointF.mono subA subC) (disjointG.symm.mono subB subD)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.four_crossing_plane_lines_contain_jordan
