import TwoAxisHelicoid.PaperTheWholeFiniteOriginalRankAtTwoSpecificOrderedCMFrameHeightsBoundsAGenuineNonzeroReturnInTheNormalFiberOfTheSpecifiedTransversePlane
import TwoAxisHelicoid.PaperEveryPrescribedFlatLevelCurvatureSingularityHasAnActualUniformlyRankedMacroscopicMaterialTurnWhoseEntireImageHasAProportionalTrueTransversePhysicalBuffer
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace unitInterval
theorem on_every_central_ray_of_the_actual_captured_spiral_one_whole_material_turn_and_a_short_true_planar_closing_segment_produce_a_nonzero_true_normal_return_with_full_integer_rank_bounded_by_the_old_rank
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1){q:s.carrier}{ℓ R:ℝ}{n:ℕ}{slope C D C₃:ℝ}
    (w:OriginalCapturedSpiralGapWitness s a q ℓ R n slope C D C₃){r η:ℝ}(rp:0<r)(lr:ℓ<r)(width:r<R/(2*D))
    (ep:0<η)(es:η≤1/64)(frame:‖graphFrameHorizontal w.band.frame m‖≤η/32){φ:ℝ}
    (start:w.graph.α<φ)(finish:φ+2*Real.pi<w.graph.α+2*Real.pi*(n:ℝ)):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let π:=fun z:E3=>z-inner ℝ z m • m
    let ξ:=fun θ:ℝ=>(Real.log r:ℂ)+(θ:ℂ)*Complex.I
    let lo:=w.band.u (ξ (φ+2*Real.pi))
    let hi:=w.band.u (ξ φ)
    let Z:=fun v:s.carrier=>w.band.frame (a • s.position v-a • s.position q)
    let F:={b:ℝ|lo<b ∧ b<hi ∧ ∃v:s.carrier,Z v=otherHalfBandMap (r,φ,b)}
    (∀u∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n,u.re=Real.log r →
      |w.band.u u|≤η*r/8 ∧ ∀v:s.carrier,dist (X v) (X (w.graph.Ψ u))≤8*η*r →
        1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) →
    F.Finite →
    ∃p p':s.carrier,((p=w.graph.Ψ (ξ φ) ∧ p'=w.graph.Ψ (ξ (φ+2*Real.pi))) ∨
      (p=w.graph.Ψ (ξ (φ+2*Real.pi)) ∧ p'=w.graph.Ψ (ξ φ))) ∧ inner ℝ (X p) m < inner ℝ (X p') m ∧
      ∃g:C(unitInterval,ℝ),g 1=inner ℝ (X p') m ∧ inner ℝ (X p) m<g 0 ∧
        (∀t,π (X p)+t.val • (π (X p')-π (X p))+g t • m∈ball (X p) (8*η*r)∩range X) ∧
        let E:={b:ℝ|inner ℝ (X p) m<b ∧ b<g 0 ∧ π (X p)+b • m∈range X}
        E.Finite ∧ Nat.card E≤Nat.card F:=by
  intro X π ξ lo hi Z F control finite
  have lp:=w.pointPair.s_pos
  have re(θ:ℝ):(ξ θ).re=Real.log r:=by simp [ξ]
  have im(θ:ℝ):(ξ θ).im=θ:=by simp [ξ]
  have step:ξ (φ+2*Real.pi)=ξ φ+logarithmicGraphStep:=by apply Complex.ext <;> simp [ξ,logarithmicGraphStep]
  have ib(θ:ℝ)(a:w.graph.α<θ)(b:θ<w.graph.α+2*Real.pi*n):ξ θ∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n:=by
    exact ⟨(re θ).symm ▸ Real.log_lt_log (by positivity:0<ℓ/4) (by linarith only [lp,lr]),(re θ).symm ▸ Real.log_lt_log rp width,(im θ).symm ▸ a,(im θ).symm ▸ b⟩
  have one:=ib φ start (by linarith only [finish,Real.pi_pos])
  have two:=ib (φ+2*Real.pi) (by linarith only [start,Real.pi_pos]) finish
  have ordered:lo<hi:=by change w.band.u (ξ (φ+2*Real.pi))<w.band.u (ξ φ);rw [step];exact w.band.order _ one (step ▸ two)
  let B:=w.band.frame.toLinearMap.comp surfaceCartesianEquiv.toLinearMap
  have eq(v:s.carrier):B (X v-X q)=Z v:=by
    change w.band.frame (surfaceCartesianEquiv (a • coordinateToEuclidean (s.position v)-a • coordinateToEuclidean (s.position q)))=_
    rw [map_sub,map_smul,map_smul,surfaceCartesian_toEuclidean,surfaceCartesian_toEuclidean]
  have point(θ:ℝ)(region:ξ θ∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n):
      B (X (w.graph.Ψ (ξ θ))-X q)=otherHalfBandMap (r,θ,w.band.u (ξ θ)):=by
    have h:=w.band.primary.graph (ξ θ) region
    simp only [sub_self,sub_zero] at h
    rw [eq]
    change Z (w.graph.Ψ (ξ θ))=logarithmicGraph w.band.u (ξ θ) at h
    rw [h]
    funext j
    fin_cases j
    · change (Complex.exp (ξ θ)).re=r*Real.cos θ
      rw [Complex.exp_re,re,im,Real.exp_log rp]
    · change (Complex.exp (ξ θ)).im=r*Real.sin θ
      rw [Complex.exp_im,re,im,Real.exp_log rp]
    · rfl
  have endPt:B (X (w.graph.Ψ (ξ (φ+2*Real.pi)))-X q)=otherHalfBandMap (r,φ,lo):=by
    rw [point _ two]
    simp [otherHalfBandMap,lo]
  have size:hi-lo≤η*r:=by
    have top:|hi|≤η*r/8:=(control _ one (re _)).1
    have bot:|lo|≤η*r/8:=(control _ two (re _)).1
    linarith only [(abs_le.mp top).2,(abs_le.mp bot).1,mul_pos ep rp]
  have tilt:‖graphFrameHorizontal w.band.frame m‖≤1/32:=by linarith only [frame,es]
  obtain ⟨p,p',pair,less,g,hit,jump,tr,⟨map⟩⟩:=the_actual_chord_between_any_two_distinct_ordered_heights_of_an_aligned_material_frame_gives_a_nonzero_true_normal_return_whose_whole_rank_is_bounded_by_its_original_fiber s normal ap w.band.frame w.band.orthogonal unit tilt (X q)
    (w.graph.Ψ (ξ (φ+2*Real.pi))) (w.graph.Ψ (ξ φ)) (mul_pos ep rp) ordered size endPt (point _ one) (by
      intro v hv t b
      simp only [mem_insert_iff,mem_singleton_iff] at hv
      rcases hv with rfl|rfl
      · exact (control _ two (re _)).2 t (by simpa only [mul_assoc] using b)
      · exact (control _ one (re _)).2 t (by simpa only [mul_assoc] using b))
  refine ⟨p,p',pair.symm,less,g,hit,jump,?_,?_⟩
  · simpa only [mul_assoc] using tr
  · let E:={b:ℝ|inner ℝ (X p) m<b ∧ b<g 0 ∧ π (X p)+b • m∈range X}
    let F':={b:ℝ|lo<b ∧ b<hi ∧ ∃v:s.carrier,B (X v-X q)=otherHalfBandMap (r,φ,b)}
    have equal:F'=F:=by ext b;simp only [F',F,mem_ofPred_eq,eq]
    have fi:F'.Finite:=equal ▸ finite
    let _:=fi.to_subtype
    let inj:E→F':=map
    have emb:Injective inj:=map.injective
    have inst:=Finite.of_injective inj emb
    exact ⟨Set.finite_coe_iff.mp inst,(Nat.card_le_card_of_injective inj emb).trans_eq (congrArg (fun S:Set ℝ=>Nat.card S) equal)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_central_ray_of_the_actual_captured_spiral_one_whole_material_turn_and_a_short_true_planar_closing_segment_produce_a_nonzero_true_normal_return_with_full_integer_rank_bounded_by_the_old_rank
