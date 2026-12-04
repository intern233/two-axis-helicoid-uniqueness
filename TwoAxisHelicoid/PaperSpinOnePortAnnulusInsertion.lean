import TwoAxisHelicoid.PaperSpinCutPortAnnularChart
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinHoledSphere
open Set Function Metric
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {I Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable (A:SpinHoledSphere I) (c:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞)

theorem insertAnnulusAtHole (target:A.core⊆c.target) (i:I):
    ∃(B:SpinHoledSphere I) (R:SpinHoledSphere Bool) (d:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞),
    B.core⊆c.target ∧ R.core⊆d.target ∧
    spinSphericalPiece A c=spinSphericalPiece B c∪spinSphericalPiece R d ∧
    spinSphericalPiece B c∩spinSphericalPiece R d=spinSphericalPort B c i ∧
    spinSphericalPort R d true=spinSphericalPort B c i ∧ spinSphericalPort R d false=spinSphericalPort A c i ∧
    (∀k,k≠i→spinSphericalPort B c k=spinSphericalPort A c k ∧ Disjoint (spinSphericalPort A c k) (spinSphericalPiece R d)) ∧
    Disjoint (spinSphericalPort A c i) (spinSphericalPiece B c):=by
  obtain ⟨t,hr,ht⟩:=exists_between (A.margin i)
  let B:=A.trimHole i hr ht
  let R:=spinConcentricAnnulus (A.positive i) hr
  let d:=A.annularChart c i
  have bc:B.core⊆A.core:=A.trimmed_core_subset i hr ht
  have rc:A.collarShell i t⊆A.core:=A.collarShell_core i ht.le
  have ring:spinSphericalPiece R d=c.symm '' A.collarShell i t:=A.annular_piece c i hr
  have inj:InjOn c.symm A.core:=c.symm.toOpenPartialHomeomorph.injOn.mono target
  have sep {K L:Set SpinRiemannSphere} (k:K⊆A.core) (l:L⊆A.core) (e:Disjoint K L):Disjoint (c.symm '' K) (c.symm '' L):=by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,w⟩
    exact Set.disjoint_left.mp e hu (inj (l hv) (k hu) w ▸ hv)
  refine ⟨B,R,d,bc.trans target,A.annular_target c target i hr ht,?_,?_,A.annular_outer_port c i hr ht,A.annular_inner_port c i hr,?_,?_⟩
  · rw [ring,spinSphericalPiece,spinSphericalPiece,A.trim_union i hr ht,image_union]
  · rw [ring,spinSphericalPiece,spinSphericalPort,←A.trim_inter i hr ht]
    ext p;constructor
    · rintro ⟨⟨z,hz,rfl⟩,⟨w,hw,e⟩⟩
      exact ⟨z,⟨hz,inj (rc hw) (bc hz) e ▸ hw⟩,rfl⟩
    · rintro ⟨w,h,rfl⟩;exact ⟨⟨w,h.1,rfl⟩,w,h.2,rfl⟩
  · intro k ne;refine ⟨congrArg (fun U=>c.symm '' U) (A.trim_circle_other i hr ht ne),?_⟩
    rw [ring];exact sep (A.circle_inside k) rc (A.other_circle_avoids_shell i ht.le ne)
  · exact sep (A.circle_inside i) bc (A.old_circle_avoids_trim i hr ht)
end TwoAxisHelicoid.Paper.SpinHoledSphere
#print axioms TwoAxisHelicoid.Paper.SpinHoledSphere.insertAnnulusAtHole
