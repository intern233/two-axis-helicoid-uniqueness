import TwoAxisHelicoid.PaperReversingThePhysicalVerticalAndPolarAngleByAGenuineCartesianHalfTurnPreservesCompleteOrderedCMBandsAndTheirCenteredInnerTwoValuedGraphs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem reflection_of_vertical_height_and_polar_angle_preserves_same_disk_realization_ambient_exhaustion_and_all_uniform_radial_lipschitz_bounds_of_an_actual_colding_minicozzi_band
    {M:Type*}(Y:M→Fin 3→ℝ)(V:Set M){lo hi μ:ℝ}{j:ℕ}{u:ℝ×ℝ→ℝ}{g:Fin j→ℝ×ℝ→ℝ}
    (main:∀x∈Icc lo hi ×ˢ Icc 0 (10*Real.pi+2*Real.pi),|u x|<μ ∧ ∃q∈V,Y q=otherHalfBandMap (x.1,x.2,u x))
    (mid:∀t:Fin j,∀x∈otherHalfBandStrip lo hi 0 (10*Real.pi),∃q∈V,Y q=otherHalfBandMap (x.1,x.2,g t x))
    (whole:∀q∈V,Y q∈otherHalfBandSpace lo hi 0 (10*Real.pi) u → ∃t:Fin j,∃x∈otherHalfBandStrip lo hi 0 (10*Real.pi),Y q=otherHalfBandMap (x.1,x.2,g t x))
    (lip:∀φ∈Icc (0:ℝ) (10*Real.pi+2*Real.pi),∀r∈Icc lo hi,∀r'∈Icc lo hi,|u (r,φ)-u (r',φ)|≤(1/100:ℝ)*|r-r'|)
    (lipg:∀t:Fin j,∀φ∈Ioo (0:ℝ) (10*Real.pi),∀r∈Ioo lo hi,∀r'∈Ioo lo hi,|g t (r,φ)-g t (r',φ)|≤(1/100:ℝ)*|r-r'|):
    let Y':=halfTurnX ∘ Y
    let u':=halfTurnColumnPrimary u
    let g':=halfTurnColumnIntermediate g
    (∀x∈Icc lo hi ×ˢ Icc 0 (10*Real.pi+2*Real.pi),|u' x|<μ ∧ ∃q∈V,Y' q=otherHalfBandMap (x.1,x.2,u' x)) ∧
    (∀t:Fin j,∀x∈otherHalfBandStrip lo hi 0 (10*Real.pi),∃q∈V,Y' q=otherHalfBandMap (x.1,x.2,g' t x)) ∧
    (∀q∈V,Y' q∈otherHalfBandSpace lo hi 0 (10*Real.pi) u' → ∃t:Fin j,∃x∈otherHalfBandStrip lo hi 0 (10*Real.pi),Y' q=otherHalfBandMap (x.1,x.2,g' t x)) ∧
    (∀φ∈Icc (0:ℝ) (10*Real.pi+2*Real.pi),∀r∈Icc lo hi,∀r'∈Icc lo hi,|u' (r,φ)-u' (r',φ)|≤(1/100:ℝ)*|r-r'|) ∧
    ∀t:Fin j,∀φ∈Ioo (0:ℝ) (10*Real.pi),∀r∈Ioo lo hi,∀r'∈Ioo lo hi,|g' t (r,φ)-g' t (r',φ)|≤(1/100:ℝ)*|r-r'|:=by
  intro Y' u' g'
  let U:=fun φ:ℝ=>12*Real.pi-φ
  let G:=fun φ:ℝ=>10*Real.pi-φ
  have ud(φ:ℝ)(hφ:φ∈Icc (0:ℝ) (10*Real.pi+2*Real.pi)):U φ∈Icc (0:ℝ) (10*Real.pi+2*Real.pi):=⟨by dsimp only [U];linarith only [hφ.2],by dsimp only [U];linarith only [hφ.1]⟩
  have gd(φ:ℝ)(hφ:φ∈Ioo (0:ℝ) (10*Real.pi)):G φ∈Ioo (0:ℝ) (10*Real.pi):=⟨sub_pos.mpr hφ.2,sub_lt_self _ hφ.1⟩
  have uf(r φ h:ℝ):halfTurnX (otherHalfBandMap (r,φ,h))=otherHalfBandMap (r,U φ,-h):=by
    convert the_horizontal_cartesian_half_turn_of_a_colding_minicozzi_band_map_reverses_its_height_and_reflects_its_angle_in_any_integral_full_turn 6 r φ h using 2;dsimp [U];ring
  have gf(r φ h:ℝ):halfTurnX (otherHalfBandMap (r,φ,h))=otherHalfBandMap (r,G φ,-h):=by
    convert the_horizontal_cartesian_half_turn_of_a_colding_minicozzi_band_map_reverses_its_height_and_reflects_its_angle_in_any_integral_full_turn 5 r φ h using 2;dsimp [G];ring
  have ui(φ:ℝ):U (U φ)=φ:=by dsimp only [U];ring
  have gi(φ:ℝ):G (G φ)=φ:=by dsimp only [G];ring
  have yinv(q:M):halfTurnX (Y' q)=Y q:=halfTurnX_linEquiv.left_inv _
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨low,q,qv,eq⟩:=main (x.1,U x.2) ⟨hx.1,ud _ hx.2⟩
    refine ⟨by simpa only [u',halfTurnColumnPrimary,abs_neg] using low,q,qv,?_⟩
    exact (congrArg halfTurnX eq).trans ((uf _ _ _).trans (by rw [ui];rfl))
  · intro t x hx
    obtain ⟨q,qv,eq⟩:=mid t.rev (x.1,G x.2) ⟨hx.1,gd _ hx.2⟩
    exact ⟨q,qv,(congrArg halfTurnX eq).trans ((gf _ _ _).trans (by rw [gi];rfl))⟩
  · rintro q qv ⟨⟨r,φ,h⟩,⟨rr,pφ,lower,upper⟩,eq⟩
    have orig:Y q=otherHalfBandMap (r,G φ,-h):=(yinv q).symm.trans ((congrArg halfTurnX eq.symm).trans (gf _ _ _))
    have a:U (φ+2*Real.pi)=G φ:=by dsimp only [U,G];ring
    have b:G φ+2*Real.pi=U φ:=by dsimp only [U,G];ring
    have inlet:Y q∈otherHalfBandSpace lo hi 0 (10*Real.pi) u:=by
      refine ⟨(r,G φ,-h),⟨rr,gd _ pφ,?_,?_⟩,orig.symm⟩
      · change u (r,G φ+2*Real.pi)< -h
        rw [b]
        change h< -u (r,U φ) at upper
        linarith only [upper]
      · change -h<u (r,G φ)
        change -u (r,U (φ+2*Real.pi))<h at lower
        rw [a] at lower
        linarith only [lower]
    obtain ⟨i,x,hx,point⟩:=whole q qv inlet
    refine ⟨i.rev,(x.1,G x.2),⟨hx.1,gd _ hx.2⟩,?_⟩
    change halfTurnX (Y q)=otherHalfBandMap (x.1,G x.2,-g i.rev.rev (x.1,G (G x.2)))
    rw [Fin.rev_rev,gi,point,gf]
  · intro φ hφ r hr w hw
    change |-u (r,U φ)- -u (w,U φ)|≤_
    rw [neg_sub_neg,abs_sub_comm (u (w,U φ))]
    exact lip _ (ud _ hφ) r hr w hw
  · intro t φ hφ r hr w hw
    change |-g t.rev (r,G φ)- -g t.rev (w,G φ)|≤_
    rw [neg_sub_neg,abs_sub_comm (g t.rev (w,G φ))]
    exact lipg t.rev _ (gd _ hφ) r hr w hw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.reflection_of_vertical_height_and_polar_angle_preserves_same_disk_realization_ambient_exhaustion_and_all_uniform_radial_lipschitz_bounds_of_an_actual_colding_minicozzi_band
