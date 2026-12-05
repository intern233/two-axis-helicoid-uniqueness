import TwoAxisHelicoid.PaperEveryTransverseExponentialSectionOnTheOriginalCutEndIsAnEmbeddedPhysicalSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Complex
open scoped Topology
/-- The same spatial threshold works for angular strips containing any
finite number of turns. Distinct log angles at a common radius remain
distinct material points. The proof applies to the original joined
physical family and uses its actual projected path. -/
theorem every_genuine_distant_original_angular_strip_is_injective_above_one_fixed_radius
    (s:PaperSurface)(m:E3)(mn:m≠0)(line:∀t:ℝ,t • m∈s.image)
    (P:E3→ℂ)(cp:Continuous P)(ker:∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)):
    let X:=coordinateToEuclidean ∘ s.position
    ∃D:ℝ,0<D ∧ ∀(B θ:ℝ),θ≠0→∀(c:ℂ),‖c‖=1→∀G:C(unitInterval×Ici B,s.carrier),
      (∀t:unitInterval,∀r:Ici B,P (X (G (t,r)))=(r:ℂ)*c*Complex.exp (((θ*(t:ℝ):ℝ):ℂ)*I))→
      InjOn G {w:unitInterval×Ici B|D≤(w.2:ℝ)}:=by
  intro X
  obtain ⟨K,compact,_,loops⟩:=every_original_end_loop_outside_one_genuine_axis_has_zero_transverse_logarithmic_increment s m mn line P cp ker
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  obtain ⟨b,hb⟩:=(compact.image (cp.comp cx)).isBounded.subset_closedBall (0:ℂ)
  let D:=max 0 b+1
  have dp:0<D:=by dsimp [D];linarith only [le_max_left (0:ℝ) b]
  have bd:b<D:=by dsimp [D];linarith only [le_max_right (0:ℝ) b]
  refine ⟨D,dp,?_⟩
  intro B θ θn c c1 G eq
  have mag(t:unitInterval)(r:Ici B)(rd:D≤(r:ℝ)):‖P (X (G (t,r)))‖=(r:ℝ):=by
    rw [eq,norm_mul,norm_mul,c1,mul_one,Complex.norm_exp]
    simp only [mul_re,ofReal_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,Real.exp_zero,mul_one,norm_real,Real.norm_of_nonneg (dp.le.trans rd)]
  have off(t:unitInterval)(r:Ici B)(rd:D≤(r:ℝ)):G (t,r)∉K:=by
    intro inside
    have ht:=mem_closedBall_zero_iff.mp (hb (mem_image_of_mem (P ∘ X) inside))
    change ‖P (X (G (t,r)))‖≤b at ht
    rw [mag _ _ rd] at ht
    linarith only [ht,rd,bd]
  rintro ⟨t,r⟩ rD ⟨u,v⟩ vD same
  have rv:r=v:=Subtype.ext ((mag t r rD).symm.trans ((congrArg (fun q=>‖P (X q)‖) same).trans (mag u v vD)))
  subst v
  let _:PathConnectedSpace unitInterval:=isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,(0:unitInterval).property⟩)
  let δ:=PathConnectedSpace.somePath t u
  let path:C(unitInterval,s.carrier):=⟨fun j=>G (δ j,r),G.continuous.comp (δ.continuous.prodMk continuous_const)⟩
  let w:C(unitInterval,ℂ):=⟨fun j=>Complex.log ((r:ℂ)*c)+((θ*(δ j:ℝ):ℝ):ℂ)*I,by fun_prop⟩
  have cne:c≠0:=norm_ne_zero_iff.mp (by rw [c1];norm_num)
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (dp.trans_le rD).ne'
  have lifted(j:unitInterval):Complex.exp (w j)=P (X (path j)):=by
    change Complex.exp (Complex.log ((r:ℂ)*c)+_)=P (X (G (δ j,r)))
    rw [Complex.exp_add,Complex.exp_log (mul_ne_zero rn cne),eq]
  have equal:=loops path w (fun j=>off (δ j) r rD) lifted (by change G (δ 0,r)=G (δ 1,r);rwa [δ.source,δ.target])
  change Complex.log ((r:ℂ)*c)+((θ*(δ 0:ℝ):ℝ):ℂ)*I=Complex.log ((r:ℂ)*c)+((θ*(δ 1:ℝ):ℝ):ℂ)*I at equal
  rw [δ.source,δ.target,add_right_inj,mul_left_inj' Complex.I_ne_zero,Complex.ofReal_inj,mul_right_inj' θn] at equal
  exact Prod.ext (Subtype.ext equal) rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_genuine_distant_original_angular_strip_is_injective_above_one_fixed_radius
