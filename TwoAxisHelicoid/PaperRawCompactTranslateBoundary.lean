import TwoAxisHelicoid.PaperRawCompactFarthestTranslateContact
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology
noncomputable section

/-- Vertical sliding on a compact subset of a genuine minimal surface.
Every nontrivial contact must be interior on both copies. This condition
can be checked using only the compact boundary and its projection.
The maximum-displacement contact would form a nonempty compact open
subset of the original connected, noncompact surface. -/
theorem raw_compact_translate_has_boundary_contact {M : Set E3} [PreconnectedSpace M]
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {K : Set M} (compact : IsCompact K) (outside:∃ x:M,x∉K)
    {v:Fin 3→ℝ} {i:Fin 3} (unit:v i=1)
    (contacts:∀ x∈K,∀ y∈K,∀ t:ℝ,0<t →
      WithLp.ofLp (x:E3)+t • v=WithLp.ofLp (y:E3) → x∈interior K ∧ y∈interior K) :
    ∀ x∈K,∀ y∈K,∀ t:ℝ,0<t → WithLp.ofLp (x:E3)+t • v≠WithLp.ofLp (y:E3) := by
  rintro p pin q qin t tp meet
  let F:M→(Fin 3→ℝ) := fun x => WithLp.ofLp (x:E3)
  have cont : Continuous F := surfaceCartesianEquiv.continuous.comp continuous_subtype_val
  let gap : M × M → ℝ := fun z => F z.2 i-F z.1 i
  have cg : Continuous gap := ((continuous_apply i).comp (cont.comp continuous_snd)).sub
    ((continuous_apply i).comp (cont.comp continuous_fst))
  let D : Set (M × M) := (K ×ˢ K) ∩ {z | F z.1+gap z • v=F z.2}
  have closed : IsClosed {z : M × M | F z.1+gap z • v=F z.2} :=
    isClosed_eq ((cont.comp continuous_fst).add (cg.smul continuous_const)) (cont.comp continuous_snd)
  have dc : IsCompact D := (compact.prod compact).inter_right closed
  have law (a b:M) (k:ℝ) (eq:F a+k • v=F b) : gap (a,b)=k := by
    have value:=congrFun eq i
    change F a i+k*v i=F b i at value
    rw [unit,mul_one] at value
    change F b i-F a i=k
    linarith
  have first:=law _ _ _ meet
  have start : (p,q)∈D:=⟨⟨pin,qin⟩,by change F p+gap (p,q) • v=F q; rw [first];exact meet⟩
  obtain ⟨z,inD,maximal⟩:=dc.exists_isMaxOn ⟨_,start⟩ cg.continuousOn
  let m:=gap z
  have positive : 0 < m := tp.trans_le (first ▸ maximal start)
  have last : ∀ k:ℝ,m<k → ∀ a∈K,∀ b∈K,F a+k • v≠F b := by
    rintro k after a ak b bk equality
    have kEq:=law a b k equality
    have ins : (a,b)∈D:=⟨⟨ak,bk⟩,by change F a+gap (a,b) • v=F b;rw [kEq];exact equality⟩
    exact after.not_ge (kEq ▸ maximal ins)
  let Q:=K ∩ ((fun x:M => F x+m • v) ⁻¹' (F '' K))
  have qc : IsClosed Q := compact.isClosed.inter
    ((compact.image cont).isClosed.preimage (cont.add continuous_const))
  have non : Q.Nonempty := ⟨z.1,inD.1.1,⟨z.2,inD.1.2,inD.2.symm⟩⟩
  have qo : IsOpen Q := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨xk,y,yk,eq⟩
    have inner:=contacts x xk y yk m positive eq.symm
    have near:=raw_compact_farthest_translate_contact hM normal inner.1 inner.2 v m eq.symm last
    filter_upwards [mem_interior_iff_mem_nhds.mp inner.1,near] with a ak witness
    obtain ⟨b,bk,hb⟩:=witness
    exact ⟨ak,⟨b,bk,hb.symm⟩⟩
  have all : Q=univ := IsClopen.eq_univ ⟨qc,qo⟩ non
  obtain ⟨x,hx⟩:=outside
  exact hx (show x∈Q from all ▸ mem_univ _).1
end
end TwoAxisHelicoid.Paper
