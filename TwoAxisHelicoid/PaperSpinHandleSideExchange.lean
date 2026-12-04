import TwoAxisHelicoid.PaperSpinSphereHandlePresentation
import TwoAxisHelicoid.PaperSpinOnePortAnnulusInsertion
import TwoAxisHelicoid.PaperSpinPhysicalSeamExchange
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinSphereHandlePresentation
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y H:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] (P:SpinSphereHandlePresentation Y H)
def seamTransition (h:H):SpinSpherePartialDiffeomorphism:=(P.armMap h).symm.trans P.map

theorem seam_exchange_diffeomorphism (h:H) (b:Bool):
    ∃S:SpinSphereDiffeomorphism,(∀u∈(P.arm h).circle b,(S:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 u] P.seamTransition h)
      ∧ S '' ((P.arm h).disk b).disk ((P.arm h).cut b)=(P.center.openHole (h,b))ᶜ
      ∧ S '' ((P.arm h).circle b)=P.center.circle (h,b):=by
  let A:=P.arm h
  let c:=P.armMap h
  let e:=!b
  have ne:b≠e:=by cases b <;> decide
  obtain ⟨t,lt,room⟩:=exists_between (A.margin e)
  let B:=A.trimHole e lt room
  have cc:B.cut b=A.cut b:=A.trim_cut_other e lt room ne
  have cir:B.circle b=A.circle b:=A.trim_circle_other e lt room ne
  have same:spinSphericalPort B c b=spinSphericalPort P.center P.map (h,b):=(congrArg (fun U=>c.symm '' U) cir).trans (P.rims h b).symm
  have inc:spinSphericalPiece B c⊆spinSphericalPiece A c:=image_mono (A.trimmed_core_subset e lt room)
  have one:spinSphericalPiece P.center P.map∩spinSphericalPiece B c⊆spinSphericalPort P.center P.map (h,b):=by
    rintro x ⟨left,right⟩
    have both:x∈spinSphericalPort P.center P.map (h,false)∪spinSphericalPort P.center P.map (h,true):=P.intersection h ▸ ⟨left,inc right⟩
    have no:x∉spinSphericalPort P.center P.map (h,e):=by
      rw [P.rims h e]
      rintro ⟨u,hu,eu⟩
      obtain ⟨v,hv,ev⟩:=right
      have eq:u=v:=c.symm.toOpenPartialHomeomorph.injOn (P.armTarget h (A.circle_inside e hu)) (P.armTarget h (A.trimmed_core_subset e lt room hv)) (eu.trans ev.symm)
      exact Set.disjoint_left.mp (A.old_circle_avoids_trim e lt room) hu (eq.symm ▸ hv)
    cases b
    · exact both.resolve_right no
    · exact both.resolve_left no
  let pieces:SpinTwoSphericalPieces Y (H×Bool) Bool:=⟨P.center,B,P.map,c,(h,b),b,P.centerTarget,(A.trimmed_core_subset e lt room).trans (P.armTarget h),same,one⟩
  obtain ⟨S,se⟩:=pieces.extend_transition
  have out:S '' ((A.disk b).disk (A.cut b))ᶜ=P.center.openHole (h,b):=by
    have o: S '' ((B.disk b).disk (B.cut b))ᶜ=P.center.openHole (h,b):=(pieces.swaps_sides se).1
    rw [cc] at o;exact o
  have inv:S '' (A.disk b).disk (A.cut b)=(P.center.openHole (h,b))ᶜ:=by
    rw [←out,show S '' ((A.disk b).disk (A.cut b))ᶜ=(S '' (A.disk b).disk (A.cut b))ᶜ from S.toEquiv.image_compl _,compl_compl]
  have bd:S '' A.circle b=P.center.circle (h,b):=by rw [←cir];exact pieces.extended_image se
  exact ⟨S,fun u hu=>se u (show u∈B.circle b from by rw [cir];exact hu),inv,bd⟩

end TwoAxisHelicoid.Paper.SpinSphereHandlePresentation
#print axioms TwoAxisHelicoid.Paper.SpinSphereHandlePresentation.seam_exchange_diffeomorphism
