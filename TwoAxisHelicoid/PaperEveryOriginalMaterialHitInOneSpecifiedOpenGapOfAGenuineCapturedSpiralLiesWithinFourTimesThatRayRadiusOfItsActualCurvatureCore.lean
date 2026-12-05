import TwoAxisHelicoid.PaperEachIntrinsicallyControlledOriginalBlowupCoreExhibitsItsActualCapturedDiskItsMacroscopicCutRadiusAndOneWholeOrderedInterleavingSpiralGapInOneFrame
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix Manifold
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold

theorem any_material_hit_whose_height_lies_between_one_prescribed_pair_of_genuine_disk_spiral_turns_is_at_most_four_projected_radii_from_the_same_curvature_core
    {S:PaperSurface}{a:ℝ}{q:S.carrier}{s R_loc:ℝ}{N:ℕ}{ε C₁ C₂ C₃:ℝ}
    (w:OriginalCapturedSpiralGapWitness S a q s R_loc N ε C₁ C₂ C₃)
    (hN:24≤N)(ep:0<ε)(small:ε≤1/1000)(total:2*Real.pi*(N:ℝ)*ε≤1/100)
    (big:8≤C₂)(hscale:8*C₂*100*s<R_loc):
    let X:=fun p:S.carrier=>a • coordinateToEuclidean (S.position p)
    let Z:=fun p=>w.band.frame (a • S.position p-a • S.position q)
    let u:=fun x:ℝ×ℝ=>w.band.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
    let strip:=otherHalfBandStrip ((3/4:ℝ)*s) ((7/24:ℝ)*R_loc/C₂) (w.graph.α+Real.pi/2)
       (w.graph.α+2*Real.pi*((N-1:ℕ):ℝ)-Real.pi/2)
    ∀x∈strip,∀b:ℝ,u (x.1,x.2+2*Real.pi)<b → b<u x → ∀p:S.carrier,
      Z p=otherHalfBandMap (x.1,x.2,b) → dist (X p) (X q)≤4*x.1:=by
  intro X Z u strip
  have hs_pos:=w.pointPair.s_pos
  have hC₂_pos:0<C₂:=by linarith
  have hR_pos:0<R_loc:=(by positivity :0<8*C₂*100*s).trans hscale
  have hs_out:100*s<R_loc/(2*C₂):=by rw [lt_div_iff₀ (by positivity : (0:ℝ)<2*C₂)];nlinarith only [hscale,mul_pos hC₂_pos hs_pos]
  let r_in_ext : ℝ := (3 / 4 : ℝ) * s
  let r_out_ext : ℝ := (7 / 24 : ℝ) * R_loc / C₂
  let φ_a : ℝ := w.graph.α + Real.pi / 2
  let φ_b : ℝ := w.graph.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2
  let u_pol : ℝ × ℝ → ℝ := fun x => w.band.u ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  have hr_in_ext_pos : 0 < r_in_ext := by dsimp [r_in_ext]; positivity
  have hr_ext_lt : r_in_ext < r_out_ext := by
    dsimp [r_in_ext, r_out_ext]
    have h1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 12 : ℝ) * (R_loc / (2 * C₂)) := by ring
    linarith only [h1, hs_out, hs_pos]
  have hmargin_in : s / 4 < (2 / 5 : ℝ) * r_in_ext := by dsimp [r_in_ext]; linarith only [hs_pos]
  have hmargin_out : (8 / 5 : ℝ) * r_out_ext < R_loc / (2 * C₂) := by
    dsimp [r_out_ext]
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    have h1 : (8 / 5 : ℝ) * ((7 / 24 : ℝ) * R_loc / C₂) = (7 / 15 : ℝ) * (R_loc / C₂) := by ring
    have h2 : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
    linarith only [hpos, h1, h2]
  have hmargin_lo : w.graph.α + 1 ≤ φ_a := by dsimp [φ_a]; linarith only [Real.pi_gt_three]
  have hmargin_hi : φ_b + 2 * Real.pi + 1 ≤ w.graph.α + 2 * Real.pi * (N : ℝ) := by
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
    dsimp [φ_b]; nlinarith only [hN1, Real.pi_gt_three]
  have hdom_ext_g : ∀ x ∈ Icc r_in_ext r_out_ext ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      (Real.log x.1 : ℂ) + (x.2 : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) w.graph.α N := by
    intro x hx
    have hρ_pos : 0 < x.1 := hr_in_ext_pos.trans_le hx.1.1
    refine ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hmargin_in, hx.1.1, hr_in_ext_pos]),
            by simp; exact Real.log_lt_log hρ_pos (by linarith only [hmargin_out, hx.1.2, hr_in_ext_pos, hr_ext_lt]),
            by simp; linarith only [hmargin_lo, hx.2.1],
            by simp; linarith only [hmargin_hi, hx.2.2]⟩
  obtain ⟨_,g,_,_,choice,_,_,_,_,bound⟩:=the_graph_of_any_true_disk_blowup_pair_has_ordered_turns_and_small_inner_height_without_global_slab_thickness w.disk w.pointPair hN ep small total big (le_refl 100) hscale w.graph
  have absH(v:ℂ):|w.band.u v|=|g v|:=by
    rcases w.band.choice with ⟨_,h⟩|⟨_,h⟩ <;> rcases choice with ⟨_,_,l⟩|⟨_,_,l⟩ <;> simp [h,l]
  intro x xs b low high p hit
  have xp:0<x.1:=hr_in_ext_pos.trans xs.1.1
  have h(θ:ℝ)(angle:θ∈Icc φ_a (φ_b+2*Real.pi)):|u (x.1,θ)|≤3*x.1:=by
    let z:ℂ:=(Real.log x.1:ℂ)+(θ:ℂ)*I
    have exp:Real.exp z.re=x.1:=by simp [z,Real.exp_log xp]
    change |w.band.u z|≤3*x.1
    rw [absH,←exp]
    apply bound _ (hdom_ext_g (x.1,θ) ⟨⟨xs.1.1.le,xs.1.2.le⟩,angle⟩)
    rw [exp];exact xs.1.1.le
  have θlo:φ_a<x.2:=xs.2.1
  have θhi:x.2<φ_b:=xs.2.2
  have h0:=abs_le.mp (h x.2 ⟨θlo.le,by linarith only [θhi,Real.pi_pos]⟩)
  have h1:=abs_le.mp (h (x.2+2*Real.pi) ⟨by linarith only [θlo,Real.pi_pos],by linarith only [θhi]⟩)
  have hgt:|b|≤3*x.1:=abs_le.mpr ⟨h1.1.trans low.le,high.le.trans h0.2⟩
  have eq:X p-X q=coordinateToEuclidean (a • S.position p-a • S.position q):=by simp [X]
  rw [dist_eq_norm,eq,←orthogonal_coord_norm_eq w.band.orthogonal,show w.band.frame (a • S.position p-a • S.position q)=otherHalfBandMap (x.1,x.2,b) from hit]
  have sq:‖coordinateToEuclidean (otherHalfBandMap (x.1,x.2,b))‖^2=x.1^2+b^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    change ‖x.1*Real.cos x.2‖^2+‖x.1*Real.sin x.2‖^2+‖b‖^2=_
    simp only [Real.norm_eq_abs,sq_abs,mul_pow]
    nlinarith only [congrArg (fun v:ℝ=>x.1^2*v) (Real.sin_sq_add_cos_sq x.2)]
  have b2:=sq_le_sq' (abs_le.mp hgt).1 (abs_le.mp hgt).2
  nlinarith only [sq,b2,xp,sq_nonneg x.1,norm_nonneg (coordinateToEuclidean (otherHalfBandMap (x.1,x.2,b)))]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_material_hit_whose_height_lies_between_one_prescribed_pair_of_genuine_disk_spiral_turns_is_at_most_four_projected_radii_from_the_same_curvature_core
