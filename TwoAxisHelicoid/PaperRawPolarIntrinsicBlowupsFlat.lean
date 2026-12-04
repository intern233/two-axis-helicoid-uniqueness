import TwoAxisHelicoid.PaperIntrinsicConicalLimitHalfspace
import TwoAxisHelicoid.PaperRawPolarHighFluxTangentMarks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- Membership of a point in the bounded intrinsic distance part of a
pointed physical limit of a single actual leaf. The coordinate displacements
are measured after translation by the centers and dilation by the given radii. -/
def PhysicallyReachableAtScale (W:Set E3)(y:ℕ→E3)(d:ℕ→ℝ)(p:E3):Prop:=
  ∃x:ℕ→E3,Tendsto x atTop (𝓝 p) ∧ ∃C:ℝ,∀ᶠ i in atTop,∃(γ:unitInterval→E3)(K:ℝ≥0),
    LipschitzWith K γ ∧ (K:ℝ)≤C*d i ∧ γ 0=y i ∧ γ 1=y i+d i • x i ∧ ∀t,γ t∈W

/-- There are actual positive high-flux marks converging to the spatial origin
such that at every smaller scale the entire bounded intrinsic distance part
lies in one closed halfspace, and every harmonic disk there through the
basepoint has exactly zero height in its normal direction. -/
theorem raw_isolated_conical_marks_all_smaller_intrinsic_blowups_flat
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0)

    (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(b:ℝ)(emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (ran:range (fun w:complexUnitDisk=>Z (w:ℂ))=A.leaf m)
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
      (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b)

    (ct:ContinuousOn φ (A.leaf m)):
    ∃(κ:ℝ)(y:ℕ→E3)(v:E3),0<κ ∧ κ<1 ∧ ‖v‖=1 ∧ κ ≤ inner ℝ v m ∧
      (∀i,y i∈A.leaf m ∧ 0<‖y i‖) ∧ Tendsto y atTop (𝓝 0) ∧ Tendsto (fun i=>|φ (y i)|) atTop atTop ∧
      ∀d:ℕ→ℝ,(∀i,0<d i) → Tendsto (fun i=>d i/‖y i‖) atTop (𝓝 0) →
        (∀p,PhysicallyReachableAtScale (A.leaf m) y d p → inner ℝ p (m-κ • v)≤0) ∧
        ∀(X:ℂ→E3)(r:ℝ),0<r → X 0=0 → (∀z∈ball (0:ℂ) r,HarmonicAt X z) →
          (∀z∈ball (0:ℂ) r,PhysicallyReachableAtScale (A.leaf m) y d (X z)) →
            ∀z∈ball (0:ℂ) r,inner ℝ (X z) (m-κ • v)=0:=by
  obtain ⟨η,ep,unb⟩:=raw_isolated_axis_polar_marks_with_conical_contact s horizontal vertical finer shrinks A iso blowup regular hits outside
    N nc unit orth m axis flat Z F φ b emb ran geo an rep ct
  let κ:=min (η/2) (1/2:ℝ)
  have kp:0<κ:=lt_min (half_pos ep) (by norm_num)
  have ke:κ<η:=(min_le_left _ _).trans_lt (half_lt_self ep)
  have k1:κ<1:=(min_le_right _ _).trans_lt (by norm_num)
  let slope(i:ℕ):ℝ:=(i:ℝ)+1
  let e(i:ℕ):ℝ:=1/slope i
  have pos(i:ℕ):0<slope i:=by dsimp [slope];positivity
  have e1(i:ℕ):e i≤1:=by dsimp [e,slope];rw [div_le_iff₀ (by positivity)];simp
  choose y leaf yp small high flux best _ using fun i:ℕ=>unb κ kp ke (e i) (one_div_pos.mpr (pos i)) (e1 i) (i:ℝ) (slope i) (pos i)
  let n(i:ℕ):=(‖y i‖)⁻¹ • y i
  have unitN(i:ℕ):‖n i‖=1:=by
    rw [show n i= (‖y i‖)⁻¹ • y i from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (yp _)),inv_mul_cancel₀ (yp _).ne']
  have center(i:ℕ):‖y i‖ • n i=y i:=smul_inv_smul₀ (yp _).ne' _
  obtain ⟨v,vu,ψ,mono,cv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (fun i=>show n i∈sphere (0:E3) 1 from by simpa only [mem_sphere,dist_zero_right] using unitN i)
  have upper:κ ≤ inner ℝ v m:=ge_of_tendsto (cv.inner tendsto_const_nhds) (.of_forall fun i=>by
    change κ ≤ inner ℝ ((‖y (ψ i)‖)⁻¹ • y (ψ i)) m
    rw [real_inner_smul_left,←div_eq_inv_mul,le_div_iff₀ (yp _)]
    have h:=high (ψ i)
    change 0 < inner ℝ (y (ψ i)) m-κ*‖y (ψ i)‖ at h
    linarith)
  have yz:Tendsto y atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) (fun i=>(small i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)
  have up:Tendsto slope atTop atTop:=tendsto_atTop_mono (fun i=>show (i:ℝ) ≤ slope i by dsimp [slope];linarith) tendsto_natCast_atTop_atTop
  have grow:Tendsto (fun i=>|φ (y i)|) atTop atTop:=tendsto_atTop_mono (fun i=>(flux i).le) tendsto_natCast_atTop_atTop
  refine ⟨κ,y ∘ ψ,v,kp,k1,by simpa only [mem_sphere,dist_zero_right] using vu,upper,fun _=>⟨leaf _,yp _⟩,
    yz.comp mono.tendsto_atTop,grow.comp mono.tendsto_atTop,?_⟩
  intro d dp ds
  have side(p:E3)(inW:PhysicallyReachableAtScale (A.leaf m) (y ∘ ψ) d p):inner ℝ p (m-κ • v)≤0:=by
    obtain ⟨x,xc,path⟩:=inW
    refine intrinsic_contact_limit_halfspace (y:=y ∘ ψ) (n:=n ∘ ψ) (slope:=slope ∘ ψ) (fun _=>yp _)
      (yz.comp mono.tendsto_atTop) (fun _=>center _) cv (fun _=>pos _) (up.comp mono.tendsto_atTop) ?_ d dp ds x xc path
    intro i γ K lp st en im
    apply conical_contact_path_quadratic_support Z F φ m b flat.1 emb geo an rep (yp (ψ i)) kp.le (pos _)
      (fun z h=>best (ψ i) z (ran ▸ h)) γ lp st en
    exact fun t=>ran ▸ im t
  exact ⟨side,fun X r rp base harm im=>harmonic_physical_disk_at_halfspace_contact X rp harm base (fun z hz=>side _ (im z hz))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_conical_marks_all_smaller_intrinsic_blowups_flat
