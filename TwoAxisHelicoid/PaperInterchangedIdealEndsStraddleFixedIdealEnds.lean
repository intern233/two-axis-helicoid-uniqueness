import TwoAxisHelicoid.PaperRealCoordinateOffTwoIdealEndpoints
import TwoAxisHelicoid.PaperIdealCircleInvolutionFiniteFixed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology
open scoped Topology
/-- Removing one fixed endpoint gives a real line. The involution fixes
the other endpoint and interchanges its two sides at every nonfixed point. -/
theorem interchanged_ideal_endpoints_have_opposite_real_parameters
    {r:ℝ}(rp:0<r)(F:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)(inv:Involutive F)
    (p q u v:RoundEndIdealCircle r)(pq:p≠q)(fp:F p=p)(fq:F q=q)(uv:u≠v)(fu:F u=v):
    (0<roundBoundaryReal p q u ∧ roundBoundaryReal p q v<0) ∨
    (0<roundBoundaryReal p q v ∧ roundBoundaryReal p q u<0):=by
  have qn:(q:ℂ)≠0:=norm_pos_iff.mp (rp.trans_eq q.property.symm)
  have diff:(p:ℂ)≠(q:ℂ):=fun eq=>pq (Subtype.ext eq)
  have norm:‖(p:ℂ)‖=‖(q:ℂ)‖:=p.property.trans q.property.symm
  obtain ⟨continuous,zinv,zreal⟩:=round_boundary_real_coordinate_inverse qn diff norm
  let Z(t:ℝ):RoundEndIdealCircle r:=⟨roundBoundaryRealInverse p q t,(zinv t).1.trans q.property⟩
  let g(x:RoundEndIdealCircle r):ℝ:=roundBoundaryReal p q x
  have nz(t:ℝ):Z t≠q:=fun eq=>(zinv t).2.1 (congrArg Subtype.val eq)
  have gz(t:ℝ):g (Z t)=t:=(zinv t).2.2
  have zg(x:RoundEndIdealCircle r)(ne:x≠q):Z (g x)=x:=Subtype.ext
    ((zreal x (x.property.trans q.property.symm) (fun eq=>ne (Subtype.ext eq))).1)
  have fnz(t:ℝ):F (Z t)≠q:=fun eq=>nz t (F.injective (eq.trans fq.symm))
  let h(t:ℝ):ℝ:=g (F (Z t))
  have cz:Continuous Z:=continuous.subtype_mk _
  have ch:Continuous h:=by
    apply continuous_iff_continuousAt.mpr;intro t
    change ContinuousAt ((roundBoundaryReal p q) ∘ (fun t:ℝ=>(F (Z t):ℂ))) t
    exact ((zreal _ ((F (Z t)).property.trans q.property.symm) (fun eq=>fnz t (Subtype.ext eq))).2).comp (f:=fun b:ℝ=>(F (Z b):ℂ)) (x:=t)
      (continuous_subtype_val.comp (F.continuous.comp cz)).continuousAt
  have i:Involutive h:=by
    intro t;change g (F (Z (g (F (Z t)))))=t
    rw [zg _ (fnz _),inv,gz]
  have uo:u≠q:=by rintro rfl;exact uv (fq.symm.trans fu)
  have tu:h (g u)=g v:=by change g (F (Z (g u)))=g v;rw [zg u uo,fu]
  have pg:g p=0:=by simp [g,roundBoundaryReal,roundBoundaryLeft]
  have z0:h 0=0:=by change g (F (Z 0))=0;rw [←pg,zg p pq,fp]
  have ne:g u≠g v:=by
    intro eq
    have vo:v≠q:=fun e=>uo (F.injective (fu.trans (e.trans fq.symm)))
    exact uv ((zg u uo).symm.trans ((congrArg Z eq).trans (zg v vo)))
  rcases ch.strictMono_of_inj i.injective with mono|anti
  · rcases lt_or_gt_of_ne ne with a|a
    · have x:=mono a;rw [←tu,i,tu] at x;exact False.elim (a.not_gt x)
    · have x:=mono a;rw [←tu,i,tu] at x;exact False.elim (a.not_gt x)
  · rcases lt_trichotomy (g u) 0 with a|a|a
    · exact Or.inr ⟨by simpa only [z0,tu] using anti a,a⟩
    · exact False.elim (ne (by rw [←tu,a,z0]))
    · exact Or.inl ⟨a,by simpa only [z0,tu] using anti a⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.interchanged_ideal_endpoints_have_opposite_real_parameters
