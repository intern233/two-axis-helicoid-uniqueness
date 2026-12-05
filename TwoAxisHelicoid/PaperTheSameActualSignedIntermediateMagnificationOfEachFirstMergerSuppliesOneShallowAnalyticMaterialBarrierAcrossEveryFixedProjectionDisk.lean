import TwoAxisHelicoid.PaperOneFixedShallowDetachedDiskAtAnyTrueFirstMergerHasAnalyticHeightOnItsFullOpenProjectionDomainAndAnEscapingNormalAxisAnchor
import TwoAxisHelicoid.PaperASecondMagnificationOfTheSameFixedProjectionSectionsWithVanishingSlopeYieldsTheEntireAffinePlaneAtTheSignedAnchorHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Zoom on the same initial sheet by the inverse distance of its true central
normal-line intersection. The original rescaling tends to zero, is infinitely
finer than the parent scale, and the full translated plane at height plus or minus
one is sampled uniformly on every fixed disk, including its normal-axis center. -/
theorem FirstMergerRawBlowdown.the_same_signed_intermediate_original_scale_has_analytic_shallow_barriers_on_every_fixed_disk
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(b:ℕ→ℝ)(σ:ℝ)(ψ:ℕ→ℂ→s.carrier),(∀i,0<b i) ∧ (σ=1 ∨ σ= -1) ∧
      Tendsto b (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>a i/b i) (D.l:Filter ℕ) (𝓝 0) ∧
      (∀ᶠ i in (D.l:Filter ℕ),b i • X (ψ i 0)=σ • m) ∧
      ∀K>0,∀ε>0,∀ᶠ i in (D.l:Filter ℕ),
        let g:=fun z=>inner ℝ m (b i • X (ψ i z))
        ContinuousOn (ψ i) (ball 0 K) ∧ (∀z∈ball (0:ℂ) K,AnalyticAt ℝ g z) ∧
        (∀z∈ball (0:ℂ) K,|g z-σ|<ε ∧ b i • X (ψ i z)=concentrationPlaneInclusion flat.1 z+g z • m) ∧
        ∀z∈ball (0:ℂ) K,∀w∈ball (0:ℂ) K,|g z-g w|≤ε*dist z w:=by
  intro X
  obtain ⟨r,rp,φ,graphs,slope,esc,zero,line⟩:=D.one_fixed_analytic_low_slope_detached_disk_with_an_escaping_axis_anchor flat
  let p:=fun i=>φ i 0
  let h:=fun i=>‖X (p i)‖
  let h':=fun i=>max (h i) 1
  let b:=fun i=>(h' i)⁻¹
  let t:=fun i=>a i*h' i
  have hp(i:ℕ):0<h' i:=zero_lt_one.trans_le (le_max_right _ _)
  have bp(i:ℕ):0<b i:=inv_pos.mpr (hp i)
  have tp(i:ℕ):0<t i:=mul_pos (D.marks.positive i) (hp i)
  have eventual:∀ᶠ i in (D.l:Filter ℕ),h' i=h i:=esc.eventually_ge_atTop 1 |>.mono fun i hi=>max_eq_left hi
  have toInf:Tendsto h' (D.l:Filter ℕ) atTop:=esc.congr' (eventual.mono fun _ e=>e.symm)
  have bz:Tendsto b (D.l:Filter ℕ) (𝓝 0):=tendsto_inv_atTop_zero.comp toInf
  have tz:Tendsto t (D.l:Filter ℕ) (𝓝 0):=zero.congr' (eventual.mono fun i e=>congrArg (fun u=>a i*u) e.symm)
  let d:=fun i=>inner ℝ m (X (p i))
  have absval:∀ᶠ i in (D.l:Filter ℕ),|d i|=h' i:=by
    filter_upwards [line,eventual] with i row eh
    rw [eh]
    change |inner ℝ m (X (p i))|=‖X (p i)‖
    calc |inner ℝ m (X (p i))|=‖inner ℝ (X (p i)) m • m‖:=by rw [norm_smul,Real.norm_eq_abs,flat.1,mul_one,real_inner_comm]
         _=‖X (p i)‖:=congrArg _ row.1.symm
  have choices:∀ᶠ i in (D.l:Filter ℕ),d i=h' i ∨ d i= -h' i:=by
    filter_upwards [absval] with i e
    rcases le_total 0 (d i) with h|h
    · exact Or.inl ((abs_of_nonneg h).symm.trans e)
    · exact Or.inr (neg_eq_iff_eq_neg.mp ((abs_of_nonpos h).symm.trans e))
  have signed:∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀ᶠ i in (D.l:Filter ℕ),d i=h' i*σ:=by
    rcases D.l.eventually_or.mp choices with plus|minus
    · exact ⟨1,Or.inl rfl,by simpa only [mul_one] using plus⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [mul_neg,mul_one] using minus⟩
  obtain ⟨σ,sg,sign⟩:=signed
  let ψ:=fun i (z:ℂ)=>φ i (t i • z)
  let Y:=fun i (z:ℂ)=>a i • X (φ i z)
  have projected:∀ᶠ i in (D.l:Filter ℕ),∀z∈closedBall (0:ℂ) r,concentrationPlaneProjection flat.1 (Y i z)=z:=graphs.mono fun i g=>g.2.2.1
  have anchor:∀ᶠ i in (D.l:Filter ℕ),inner ℝ m (Y i 0)=t i*σ:=by
    filter_upwards [sign] with i hi
    change inner ℝ m (a i • X (p i))=a i*h' i*σ
    rw [real_inner_smul_right,show inner ℝ m (X (p i))=h' i*σ from hi,mul_assoc]
  have rows:=the_same_low_slope_projected_material_sections_converge_to_the_entire_offset_plane_when_magnified_about_their_signed_axis_height flat.1 Y rp projected slope t tp tz anchor
  refine ⟨b,σ,ψ,bp,sg,bz,?_,?_,?_⟩
  · apply tz.congr
    intro i;change a i*h' i=a i/(h' i)⁻¹;rw [div_inv_eq_mul]
  · filter_upwards [sign,line] with i si li
    change b i • X (φ i (t i • 0))=σ • m
    rw [smul_zero,show X (φ i 0)=inner ℝ (X (p i)) m • m from li.1,real_inner_comm m (X (p i)),show inner ℝ m (X (p i))=h' i*σ from si,smul_smul]
    simp only [b,←mul_assoc,inv_mul_cancel₀ (hp i).ne',one_mul]
  · intro K kp ε ep
    have tk:Tendsto (fun i=>t i*K) (D.l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul] using tz.mul_const K
    filter_upwards [rows K kp ε ep,graphs,tk.eventually_lt_const rp,slope ε ep] with i close gs small sliding
    let V:ℂ→L[ℝ]ℂ:=t i • ContinuousLinearMap.id ℝ ℂ
    let g:=fun z=>inner ℝ m (b i • X (ψ i z))
    let P:=concentrationPlaneProjection flat.1
    let J:=concentrationPlaneInclusion flat.1
    have inside:MapsTo V (ball 0 K) (ball 0 r):=by
      intro z hz
      change t i • z∈ball (0:ℂ) r
      rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (tp i).le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) (tp i)).trans small
    have factor:(t i)⁻¹*a i=b i:=by dsimp [t,b];field_simp [(hp i).ne',(D.marks.positive i).ne']
    have physical(z:ℂ):b i • X (ψ i z)=(t i)⁻¹ • Y i (V z):=by rw [show Y i (V z)=a i • X (ψ i z) from rfl,smul_smul,factor]
    refine ⟨gs.1.comp V.continuous.continuousOn (fun z hz=>ball_subset_closedBall (inside hz)),?_,?_,?_⟩
    · intro z hz
      have an:=gs.2.2.2 (V z) (inside hz)
      have p:(AnalyticAt ℝ (fun w=>(t i)⁻¹*inner ℝ m (Y i (V w))) z):=analyticAt_const.mul (an.comp (V.analyticAt z))
      apply p.congr
      exact Eventually.of_forall fun w=>by
        change (t i)⁻¹*inner ℝ m (Y i (V w))=inner ℝ m (b i • X (ψ i w))
        rw [physical w];exact (real_inner_smul_right _ _ _).symm
    · intro z hz
      have pi:P (b i • X (ψ i z))=z:=by
        rw [physical,map_smul,show P (Y i (V z))=V z from gs.2.2.1 _ (ball_subset_closedBall (inside hz))]
        exact inv_smul_smul₀ (tp i).ne' z
      have proj(v:E3):J (P v)=v-inner ℝ m v • m:=by
        rw [real_inner_comm v m]
        change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
        rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply];rfl
      have id:=proj (b i • X (ψ i z))
      rw [pi] at id
      have decomp:b i • X (ψ i z)=J z+g z • m:=(eq_sub_iff_add_eq.mp id).symm
      refine ⟨?_,decomp⟩
      have d:=close z (ball_subset_closedBall hz)
      change dist ((t i)⁻¹ • Y i (V z)) (J z+σ • m)<ε at d
      rw [←physical, decomp] at d
      change dist (J z+g z • m) (J z+σ • m)<ε at d
      rw [dist_add_left,dist_eq_norm,←sub_smul,norm_smul,flat.1,mul_one,Real.norm_eq_abs] at d
      exact d
    · intro z hz w hw
      have s0:=sliding (V z) (ball_subset_closedBall (inside hz)) (V w) (ball_subset_closedBall (inside hw))
      have atz(v:ℂ):g v=(t i)⁻¹*inner ℝ m (Y i (V v)):=by
        change inner ℝ m (b i • X (ψ i v))=_
        rw [physical];exact real_inner_smul_right _ _ _
      change |g z-g w|≤ε*dist z w
      rw [atz,atz,←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (tp i))]
      have d0:dist (V z) (V w)=t i*dist z w:=by
        change dist (t i • z) (t i • w)=_
        rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (tp i).le,dist_eq_norm]
      rw [d0] at s0
      calc (t i)⁻¹*|inner ℝ m (Y i (V z))-inner ℝ m (Y i (V w))|≤(t i)⁻¹*(ε*(t i*dist z w)):=mul_le_mul_of_nonneg_left s0 (inv_pos.mpr (tp i)).le
           _=ε*dist z w:=by field_simp [(tp i).ne']
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.the_same_signed_intermediate_original_scale_has_analytic_shallow_barriers_on_every_fixed_disk
