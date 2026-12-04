import TwoAxisHelicoid.PaperSpinSlitRegularPullback
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex Function
open scoped Topology Manifold ContDiff BigOperators
variable {Y J:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [Fintype J]

theorem spin_slit_count_disjoint_multicurve (e:OpenPartialHomeomorph Y ℂ) (big:closedBall (0:ℂ) 2⊆e.target)
    {s:ℝ} (sb:|s|≤1/4) (u:J→SpinEmbeddedCircle Y) (apart:spinEmbeddedFamilyApart u)
    (f:Y→ℝ) (zero:f ⁻¹' {0}=⋃j,range (u j).curve.map) (v:J→C(OrientationCircle,OrientationCircle))
    (same:∀j t,v j t=spinSurfaceSlitCut e s ((u j).curve.map t)) (reg:∀j,spinCircleZeroRegular (v j)):
    let T: Set ℝ:={x|x∈Ioo (0:ℝ) 1 ∧ f (e.symm (spinSlitPoint x s))=0}
    T.Finite ∧ (T.ncard:ZMod 2)=∑j,spinOrientationDegreeCharacter (geometricCircleHomologyClass (v j)):=by
  classical
  intro T
  let W (j:J):Set OrientationCircle:=(v j) ⁻¹' {0}
  let fi (j:J):Fintype (W j):=(reg j).finite.fintype
  let g (a:Σj,W j):ℝ:=(e ((u a.1).curve.map a.2.1)).re
  have info (a:Σj,W j):let y:=(u a.1).curve.map a.2.1;
                        y∈e.source ∧ (e y).re∈Ioo (0:ℝ) 1 ∧ (e y).im=s:=by
    have h:v a.1 a.2.1=0:=a.2.2
    rw [same,spinSurfaceSlitCut_zero] at h
    exact h
  have value (a:Σj,W j):spinSlitPoint (g a) s=e ((u a.1).curve.map a.2.1):=Complex.ext (by simp [g]) (by simp [(info a).2.2])
  have image (a:Σj,W j):g a∈T:=by
    refine ⟨(info a).2.1,?_⟩
    rw [value a,e.left_inv (info a).1]
    exact (show (u a.1).curve.map a.2.1∈f ⁻¹' {0} by rw [zero];exact mem_iUnion.mpr ⟨a.1,mem_range_self _⟩)
  let G (a:Σj,W j):T:=⟨g a,image a⟩
  have inj:Injective G:=by
    rintro ⟨i,t⟩ ⟨j,h⟩ eq
    have ee:=congrArg (fun z:T=>spinSlitPoint z.val s) eq
    change spinSlitPoint (g ⟨i,t⟩) s=spinSlitPoint (g ⟨j,h⟩) s at ee
    rw [value,value] at ee
    have matchY:=e.injOn (info ⟨i,t⟩).1 (info ⟨j,h⟩).1 ee
    have ij:i=j:=by
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) (mem_range_self t.val) ⟨h.val,matchY.symm⟩
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext ((u i).injective matchY))
  have sur:Surjective G:=by
    rintro ⟨x,hx,z⟩
    let k:=spinSlitPoint x s
    have kt:=big (spin_slit_point_mem_disk ⟨hx.1.le,hx.2.le⟩ sb)
    have carrier:e.symm k∈⋃j,range (u j).curve.map:=zero ▸ (show e.symm k∈f ⁻¹' {0} from z)
    obtain ⟨j,t,eq⟩:=mem_iUnion.mp carrier
    have src:(u j).curve.map t∈e.source:=eq ▸ e.map_target kt
    have val:e ((u j).curve.map t)=k:=eq ▸ e.right_inv kt
    have mem:t∈W j:=by
      change v j t=0
      rw [same,spinSurfaceSlitCut_zero,val]
      exact ⟨src,by simpa [k] using hx,by simp [k]⟩
    exact ⟨⟨j,t,mem⟩,Subtype.ext (by change (e ((u j).curve.map t)).re=x;rw [val];simp [k])⟩
  let equiv: (Σj,W j) ≃ T:=Equiv.ofBijective G ⟨inj,sur⟩
  let :Fintype T:=Fintype.ofEquiv _ equiv
  have count:T.ncard=∑j,(W j).ncard:=by
    simp only [Set.ncard_eq_toFinset_card',Set.toFinset_card]
    rw [←Fintype.card_congr equiv,Fintype.card_sigma]
  exact ⟨Set.toFinite _,by rw [count,Nat.cast_sum];exact Finset.sum_congr rfl (fun j _=>regular_fiber_count_is_singular_character _ (reg j))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_slit_count_disjoint_multicurve
